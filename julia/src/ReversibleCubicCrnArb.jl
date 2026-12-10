module ReversibleCubicCrnArb

using Arblib
using JSON
using Printf
using SHA

export EXPECTED_WITNESS_SHA256,
       EXPECTED_CYCLE_LABELS,
       CubicSystem,
       load_witness,
       verify_witness_sha256,
       audit_cubic_system,
       verify_cycle,
       verify_pairwise_disjointness

const EXPECTED_WITNESS_SHA256 = "82daea6ac5517333788a4959089192935ecc3c39110b11e93c2bf4b6079db15c"
const EXPECTED_CYCLE_LABELS = [
    "F1_1", "F1_2", "F1_3", "F1_4", "F1_5", "F1_6",
    "F2_1", "F2_2", "F2_3", "F2_4",
]

# =============================================================================
# Sound FLINT-Arb ball-arithmetic helpers
# =============================================================================

@inline function arb_lbound_arf(x::Arb)
    return lbound(Arf, x)
end

@inline function arb_ubound_arf(x::Arb)
    return ubound(Arf, x)
end

@inline function arb_abs_ubound_arf(x::Arb)
    return abs_ubound(Arf, x)
end

@inline function arb_mid_arb(x::Arb)
    return midpoint(Arb, x)
end

@inline function arb_mid_f64(x::Arb)
    return Float64(midpoint(Arf, x))
end

@inline function arb_abs_ubound_f64(x::Arb)
    u = abs_ubound(Arf, x)
    val = Float64(u)
    return isfinite(val) ? nextfloat(val) : Inf
end

@inline function arb_width_f64(x::Arb)
    lo = arb_lbound_arf(x)
    hi = arb_ubound_arf(x)
    diff = Arb(hi; prec = precision(x)) - Arb(lo; prec = precision(x))
    return arb_abs_ubound_f64(diff)
end

function arb_to_f64_bounds(x::Arb)
    p = precision(x)
    lo_exact = arb_lbound_arf(x)
    hi_exact = arb_ubound_arf(x)
    lo_f64 = prevfloat(Float64(lo_exact))
    hi_f64 = nextfloat(Float64(hi_exact))
    @assert isfinite(lo_f64) && isfinite(hi_f64) "Non-finite Float64 enclosure bound"
    @assert Arf(lo_f64; prec = p) <= lo_exact "Lower bound soundness check failed"
    @assert Arf(hi_f64; prec = p) >= hi_exact "Upper bound soundness check failed"
    return (lo_f64, hi_f64)
end

@inline function arb_from_interval_arf(lo::Arf, hi::Arf, prec::Int)
    return Arb((lo, hi); prec = prec)
end

@inline function arb_union(a::Arb, b::Arb)
    return Arblib.union(a, b)
end

function arb_inflate(x::Arb, rel_pad::Float64, abs_pad::Float64)
    p = precision(x)
    lo = arb_lbound_arf(x)
    hi = arb_ubound_arf(x)
    half_w = (Arb(hi; prec = p) - Arb(lo; prec = p)) * Arb(0.5; prec = p)
    extra = half_w * Arb(rel_pad; prec = p) + Arb(abs_pad; prec = p)
    res = copy(x)
    Arblib.add_error!(res, extra)
    return res
end

@inline function arb_box_inflate(box::NTuple{2, Arb}, rel_pad::Float64, abs_pad::Float64)
    return (arb_inflate(box[1], rel_pad, abs_pad), arb_inflate(box[2], rel_pad, abs_pad))
end

@inline function arb_box_union(b1::NTuple{2, Arb}, b2::NTuple{2, Arb})
    return (arb_union(b1[1], b2[1]), arb_union(b1[2], b2[2]))
end

@inline function arb_disjoint_2d(b1::NTuple{2, Arb}, b2::NTuple{2, Arb})
    return iszero(Arblib.overlaps(b1[1], b2[1])) || iszero(Arblib.overlaps(b1[2], b2[2]))
end

@inline function arb_contains_interior(outer::Arb, inner::Arb)
    return !iszero(Arblib.contains_interior(outer, inner))
end

@inline function mat2_mul_arb(A::NTuple{4, Arb}, B::NTuple{4, Arb})
    return (
        A[1] * B[1] + A[2] * B[3],
        A[1] * B[2] + A[2] * B[4],
        A[3] * B[1] + A[4] * B[3],
        A[3] * B[2] + A[4] * B[4],
    )
end

@inline function mat2_vec_arb(A::NTuple{4, Arb}, v::NTuple{2, Arb})
    return (
        A[1] * v[1] + A[2] * v[2],
        A[3] * v[1] + A[4] * v[2],
    )
end

function mat2_inv_arb(Q::NTuple{4, Arb})
    det = Q[1] * Q[4] - Q[2] * Q[3]
    if !iszero(Arblib.contains_zero(det))
        error("Singular 2x2 Lohner QR frame matrix")
    end
    inv_det = Arb(1; prec = precision(det)) / det
    return (Q[4] * inv_det, -Q[2] * inv_det, -Q[3] * inv_det, Q[1] * inv_det)
end

function gram_schmidt_2x2_arb(M::NTuple{4, Arb}, prec::Int)
    m00 = arb_mid_f64(M[1])
    m01 = arb_mid_f64(M[2])
    m10 = arb_mid_f64(M[3])
    m11 = arb_mid_f64(M[4])
    n0 = hypot(m00, m10)
    n1 = hypot(m01, m11)
    if n1 > n0
        c0x, c0y, n0 = m01, m11, n1
    else
        c0x, c0y = m00, m10
    end
    if n0 < 1e-300 || !isfinite(n0)
        return (Arb(1; prec = prec), Arb(0; prec = prec), Arb(0; prec = prec), Arb(1; prec = prec))
    end
    q00 = c0x / n0
    q10 = c0y / n0
    q01 = -q10
    q11 = q00
    return (Arb(q00; prec = prec), Arb(q01; prec = prec), Arb(q10; prec = prec), Arb(q11; prec = prec))
end

# =============================================================================
# Witness loading & exact cubic rational system
# =============================================================================

function verify_witness_sha256(path::AbstractString; expected::AbstractString = EXPECTED_WITNESS_SHA256)
    digest = open(path, "r") do io
        bytes2hex(sha256(io))
    end
    if digest != expected
        error("SHA-256 mismatch for $path: got $digest, expected $expected")
    end
    return digest
end

function load_witness(path::AbstractString)
    verify_witness_sha256(path)
    return JSON.parsefile(path)
end

struct ExactTerm
    px::Int
    py::Int
    num::BigInt
    den::BigInt
end

function parse_exact_terms(raw_terms)
    terms = ExactTerm[]
    for t in raw_terms
        px = Int(t["px"])
        py = Int(t["py"])
        num = BigInt(t["num"])
        den = BigInt(t["den"])
        @assert px >= 0 && py >= 0 && (px + py) <= 3 "Term degree out of cubic range: ($px, $py)"
        @assert den > 0 "Non-positive denominator"
        push!(terms, ExactTerm(px, py, num, den))
    end
    return terms
end

function exact_rational_to_arb(num::BigInt, den::BigInt, prec::Int)
    a_num = Arb(string(num); prec = prec)
    a_den = Arb(string(den); prec = prec)
    return a_num / a_den
end

"""
Exact planar cubic polynomial vector field:
    x' = P(x, y),   y' = Q(x, y)
with monomial ordering:
    1: (0,0), 2: (1,0), 3: (0,1),
    4: (2,0), 5: (1,1), 6: (0,2),
    7: (3,0), 8: (2,1), 9: (1,2), 10: (0,3)
and degree <= 2 partial derivatives Px, Py, Qx, Qy on monomials 1..6.
"""
struct CubicSystem
    prec::Int
    bf_prec::Int
    p_raw::Vector{ExactTerm}
    q_raw::Vector{ExactTerm}
    # 10 cubic coefficients in Arb
    p_arb::NTuple{10, Arb}
    q_arb::NTuple{10, Arb}
    # 6 quadratic Jacobian coefficients in Arb
    px_arb::NTuple{6, Arb}
    py_arb::NTuple{6, Arb}
    qx_arb::NTuple{6, Arb}
    qy_arb::NTuple{6, Arb}
    # BigFloat copies (for non-rigorous preconditioner R only)
    p_bf::NTuple{10, BigFloat}
    q_bf::NTuple{10, BigFloat}
    px_bf::NTuple{6, BigFloat}
    py_bf::NTuple{6, BigFloat}
    qx_bf::NTuple{6, BigFloat}
    qy_bf::NTuple{6, BigFloat}
    # Precomputed 1/(k+1) tables
    inv_arb::Vector{Arb}
    inv_bf::Vector{BigFloat}
end

function mono_index(px::Int, py::Int)
    px == 0 && py == 0 && return 1
    px == 1 && py == 0 && return 2
    px == 0 && py == 1 && return 3
    px == 2 && py == 0 && return 4
    px == 1 && py == 1 && return 5
    px == 0 && py == 2 && return 6
    px == 3 && py == 0 && return 7
    px == 2 && py == 1 && return 8
    px == 1 && py == 2 && return 9
    px == 0 && py == 3 && return 10
    error("Invalid cubic monomial ($px, $py)")
end

function build_cubic_system(sys_dict, prec::Int)
    bf_prec = prec + 64
    setprecision(Arb, prec)
    setprecision(BigFloat, bf_prec)

    p_raw = parse_exact_terms(sys_dict["P"])
    q_raw = parse_exact_terms(sys_dict["Q"])

    p_rat = fill(Rational{BigInt}(0), 10)
    q_rat = fill(Rational{BigInt}(0), 10)
    for t in p_raw
        p_rat[mono_index(t.px, t.py)] += Rational{BigInt}(t.num, t.den)
    end
    for t in q_raw
        q_rat[mono_index(t.px, t.py)] += Rational{BigInt}(t.num, t.den)
    end

    # Exact symbolic partials in Rational{BigInt}
    # Index mapping: 1:(0,0), 2:(1,0), 3:(0,1), 4:(2,0), 5:(1,1), 6:(0,2),
    #                7:(3,0), 8:(2,1), 9:(1,2), 10:(0,3)
    px_rat = [p_rat[2], 2 * p_rat[4], p_rat[5], 3 * p_rat[7], 2 * p_rat[8], p_rat[9]]
    py_rat = [p_rat[3], p_rat[5], 2 * p_rat[6], p_rat[8], 2 * p_rat[9], 3 * p_rat[10]]
    qx_rat = [q_rat[2], 2 * q_rat[4], q_rat[5], 3 * q_rat[7], 2 * q_rat[8], q_rat[9]]
    qy_rat = [q_rat[3], q_rat[5], 2 * q_rat[6], q_rat[8], 2 * q_rat[9], 3 * q_rat[10]]

    to_arb10(v) = ntuple(i -> exact_rational_to_arb(numerator(v[i]), denominator(v[i]), prec), 10)
    to_arb6(v)  = ntuple(i -> exact_rational_to_arb(numerator(v[i]), denominator(v[i]), prec), 6)
    to_bf10(v)  = ntuple(i -> BigFloat(numerator(v[i])) / BigFloat(denominator(v[i])), 10)
    to_bf6(v)   = ntuple(i -> BigFloat(numerator(v[i])) / BigFloat(denominator(v[i])), 6)

    inv_arb = [Arb(1; prec = prec) / Arb(k; prec = prec) for k in 1:96]
    inv_bf  = [BigFloat(1) / BigFloat(k) for k in 1:96]

    return CubicSystem(
        prec, bf_prec, p_raw, q_raw,
        to_arb10(p_rat), to_arb10(q_rat),
        to_arb6(px_rat), to_arb6(py_rat), to_arb6(qx_rat), to_arb6(qy_rat),
        to_bf10(p_rat), to_bf10(q_rat),
        to_bf6(px_rat), to_bf6(py_rat), to_bf6(qx_rat), to_bf6(qy_rat),
        inv_arb, inv_bf,
    )
end

# =============================================================================
# Exact rational witness & cubic system audit (Job 1)
# =============================================================================

function audit_cubic_system(witness_path::AbstractString)
    digest = verify_witness_sha256(witness_path)
    data = JSON.parsefile(witness_path)
    systems = data["systems"]
    @assert length(systems) == 1 "Expected exactly 1 system in witness_crn.json"
    s = systems[1]
    @assert s["id"] == "crn_cubic_r3_10" "Unexpected system id: $(s["id"])"
    @assert Int(s["expected_cycles"]) == 10 "Expected 10 cycles"

    p_raw = parse_exact_terms(s["P"])
    q_raw = parse_exact_terms(s["Q"])

    p_rat = fill(Rational{BigInt}(0), 10)
    q_rat = fill(Rational{BigInt}(0), 10)
    for t in p_raw
        @assert t.num != 0 "P has zero numerator term"
        p_rat[mono_index(t.px, t.py)] += Rational{BigInt}(t.num, t.den)
    end
    for t in q_raw
        @assert t.num != 0 "Q has zero numerator term"
        q_rat[mono_index(t.px, t.py)] += Rational{BigInt}(t.num, t.den)
    end
    deg_P = maximum(t.px + t.py for t in p_raw)
    deg_Q = maximum(t.px + t.py for t in q_raw)
    @assert deg_P == 3 && deg_Q == 3 "Expected exact degree 3 for P and Q"

    # Exact strict Hars-Toth boundary positivity
    for idx in (1, 3, 6, 10)
        @assert p_rat[idx] > 0 "Strict Hars-Toth violated in P at index $idx"
    end
    for idx in (1, 2, 4, 7)
        @assert q_rat[idx] > 0 "Strict Hars-Toth violated in Q at index $idx"
    end

    # Exact 15-pair (30 directed reactions) strictly reversible R(3) mass-action algebraic replay
    rev_pairs = s["reversible_pairs"]
    reactions = s["reactions"]
    @assert length(rev_pairs) == 15 "Expected 15 bidirectional R(3) reaction pairs"
    @assert length(reactions) == 30 "Expected 30 directed elementary R(3) reactions"
    rec_p = fill(Rational{BigInt}(0), 10)
    rec_q = fill(Rational{BigInt}(0), 10)
    directed_edges = Dict{Tuple{Tuple{Int, Int}, Tuple{Int, Int}}, Rational{BigInt}}()
    rates = Rational{BigInt}[]
    for rx in reactions
        ax = Int(rx["react_x"]); ay = Int(rx["react_y"])
        bx = Int(rx["prod_x"]);  by = Int(rx["prod_y"])
        @assert ax >= 0 && ay >= 0 && bx >= 0 && by >= 0
        @assert ax + ay <= 3 && bx + by <= 3 "Reaction $(rx["id"]) exceeds R(3) molecularity 3"
        @assert abs(bx - ax) <= 1 && abs(by - ay) <= 1 && (ax, ay) != (bx, by)
        rate = Rational{BigInt}(BigInt(rx["rate_num"]), BigInt(rx["rate_den"]))
        @assert rate > 0 "Reaction $(rx["id"]) has non-positive rate"
        push!(rates, rate)
        directed_edges[((ax, ay), (bx, by))] = rate
        mi = mono_index(ax, ay)
        rec_p[mi] += Rational{BigInt}(bx - ax) * rate
        rec_q[mi] += Rational{BigInt}(by - ay) * rate
    end
    @assert rec_p == p_rat && rec_q == q_rat "Mass-action replay does not match (P, Q) identically"

    # Verify exact strict reversibility (every directed edge has its exact positive-rate reverse)
    for ((u, v), k) in directed_edges
        @assert haskey(directed_edges, (v, u)) && directed_edges[(v, u)] > 0 "Missing reverse reaction $v -> $u"
    end

    # Verify 1 single strongly connected linkage class over all 10 trimolecular complexes
    all_complexes = Set{Tuple{Int, Int}}((a, b) for a in 0:3 for b in 0:(3 - a))
    seen = Set{Tuple{Int, Int}}([(0, 0)])
    stack = Tuple{Int, Int}[(0, 0)]
    while !isempty(stack)
        cur = pop!(stack)
        for ((u, v), _) in directed_edges
            if u == cur && !(v in seen)
                push!(seen, v)
                push!(stack, v)
            end
        end
    end
    @assert seen == all_complexes "Network does not form a single connected linkage class!"

    dr_rat = maximum(rates) / minimum(rates)
    @assert dr_rat < Rational{BigInt}(127, 1) "Rate dynamic range exceeds 127: $(Float64(dr_rat))"

    # Exact Rational{BigInt} equilibria and focus linearizations at F1 and F2
    eval_poly_rat(terms, x, y) = sum(Rational{BigInt}(t.num, t.den) * (x^t.px) * (y^t.py) for t in terms)
    eval_dx_rat(terms, x, y) = sum(
        t.px > 0 ? Rational{BigInt}(t.num * t.px, t.den) * (x^(t.px - 1)) * (y^t.py) : Rational{BigInt}(0)
        for t in terms
    )
    eval_dy_rat(terms, x, y) = sum(
        t.py > 0 ? Rational{BigInt}(t.num * t.py, t.den) * (x^t.px) * (y^(t.py - 1)) : Rational{BigInt}(0)
        for t in terms
    )

    f1x = Rational{BigInt}(103, 64);  f1y = Rational{BigInt}(245, 128)
    f2x = Rational{BigInt}(271, 128); f2y = Rational{BigInt}(39, 32)
    @assert eval_poly_rat(p_raw, f1x, f1y) == 0 && eval_poly_rat(q_raw, f1x, f1y) == 0 "F1 not exact eq"
    @assert eval_poly_rat(p_raw, f2x, f2y) == 0 && eval_poly_rat(q_raw, f2x, f2y) == 0 "F2 not exact eq"

    j1 = (eval_dx_rat(p_raw, f1x, f1y), eval_dy_rat(p_raw, f1x, f1y), eval_dx_rat(q_raw, f1x, f1y), eval_dy_rat(q_raw, f1x, f1y))
    tr_f1 = j1[1] + j1[4]; det_f1 = j1[1] * j1[4] - j1[2] * j1[3]
    @assert tr_f1 < 0 && det_f1 > 0 && tr_f1^2 - 4 * det_f1 < 0 "F1 not strictly attracting focus"

    j2 = (eval_dx_rat(p_raw, f2x, f2y), eval_dy_rat(p_raw, f2x, f2y), eval_dx_rat(q_raw, f2x, f2y), eval_dy_rat(q_raw, f2x, f2y))
    tr_f2 = j2[1] + j2[4]; det_f2 = j2[1] * j2[4] - j2[2] * j2[3]
    @assert tr_f2 > 0 && det_f2 > 0 && tr_f2^2 - 4 * det_f2 < 0 "F2 not strictly repelling focus"

    # Exact Rational{BigInt} SOS global quadratic Lyapunov certificate for V(X,Y) = (X^2+Y^2)/2
    ly = s["lyapunov_sos"]
    @assert Int(ly["a"]) == 1 && Int(ly["b"]) == 0 && Int(ly["c"]) == 1
    eps = Rational{BigInt}(BigInt(ly["eps_num"]), BigInt(ly["eps_den"]))
    t_gram = Rational{BigInt}(BigInt(ly["gram_t_num"]), BigInt(ly["gram_t_den"]))
    r_star = Rational{BigInt}(BigInt(ly["trapping_radius"]))
    A4 = -p_rat[7] - eps
    A3 = -(p_rat[8] + q_rat[7])
    A2 = -(p_rat[9] + q_rat[8]) - 2 * eps
    A1 = -(p_rat[10] + q_rat[9])
    A0 = -q_rat[10] - eps
    g00 = A4; g01 = A3 // 2; g02 = t_gram
    g11 = A2 - 2 * t_gram; g12 = A1 // 2; g22 = A0
    d1 = g00
    d2 = g00 * g11 - g01^2
    d3 = g00 * (g11 * g22 - g12^2) - g01 * (g01 * g22 - g12 * g02) + g02 * (g01 * g12 - g11 * g02)
    @assert d1 > 0 && d2 > 0 && d3 > 0 "SOS Gram matrix not strictly positive definite"
    c2_20 = p_rat[2]; c2_11 = p_rat[3] + q_rat[2]; c2_02 = q_rat[3]
    @assert c2_20 < 0 && c2_11^2 - 4 * c2_20 * c2_02 < 0 "Quadratic term not negative definite"
    b3 = abs(p_rat[4]) + abs(p_rat[5] + q_rat[4]) + abs(p_rat[6] + q_rat[5]) + abs(q_rat[6])
    b1 = abs(p_rat[1]) + abs(q_rat[1])
    @assert eps * r_star^4 > b3 * r_star^3 + b1 * r_star "Trapping radius R* bound failed"

    labels = [String(c["label"]) for c in s["cycles"]]
    @assert labels == EXPECTED_CYCLE_LABELS "Cycle labels mismatch: $labels"

    return (
        sha256 = digest,
        deg_P = 3,
        deg_Q = 3,
        n_terms_P = length(p_raw),
        n_terms_Q = length(q_raw),
        n_pairs = length(rev_pairs),
        n_reactions = length(reactions),
        rate_dr = Float64(dr_rat),
        trapping_radius = Int(ly["trapping_radius"]),
        tr_f1 = Float64(tr_f1),
        det_f1 = Float64(det_f1),
        tr_f2 = Float64(tr_f2),
        det_f2 = Float64(det_f2),
        n_cycles = length(labels),
    )
end

# =============================================================================
# Non-rigorous BigFloat ODE + variational integrator (ONLY for preconditioner R)
# =============================================================================

function eval_rhs_bf(sys::CubicSystem, x::BigFloat, y::BigFloat)
    x2 = x * x
    xy = x * y
    y2 = y * y
    x3 = x2 * x
    x2y = x2 * y
    xy2 = xy * y
    y3 = y2 * y
    p = sys.p_bf
    q = sys.q_bf
    vx = p[1] + p[2]*x + p[3]*y + p[4]*x2 + p[5]*xy + p[6]*y2 + p[7]*x3 + p[8]*x2y + p[9]*xy2 + p[10]*y3
    vy = q[1] + q[2]*x + q[3]*y + q[4]*x2 + q[5]*xy + q[6]*y2 + q[7]*x3 + q[8]*x2y + q[9]*xy2 + q[10]*y3
    return (vx, vy)
end

function taylor_step_bf_var(sys::CubicSystem, x0::BigFloat, y0::BigFloat, h::BigFloat, order::Int)
    z = BigFloat(0)
    cx = fill(z, order + 1)
    cy = fill(z, order + 1)
    cx[1] = x0
    cy[1] = y0

    x2  = fill(z, order)
    xy  = fill(z, order)
    y2  = fill(z, order)
    j00 = fill(z, order)
    j01 = fill(z, order)
    j10 = fill(z, order)
    j11 = fill(z, order)

    p = sys.p_bf; q = sys.q_bf
    px = sys.px_bf; py = sys.py_bf; qx = sys.qx_bf; qy = sys.qy_bf
    inv_bf = sys.inv_bf

    for k in 0:(order - 1)
        idx = k + 1
        sx2 = z; sxy = z; sy2 = z
        for j in 0:k
            xj = cx[j + 1]; yj = cy[j + 1]
            xk = cx[k - j + 1]; yk = cy[k - j + 1]
            sx2 += xj * xk
            sxy += xj * yk
            sy2 += yj * yk
        end
        x2[idx] = sx2; xy[idx] = sxy; y2[idx] = sy2

        sx3 = z; sx2y = z; sxy2 = z; sy3 = z
        for j in 0:k
            x2j = x2[j + 1]; xyj = xy[j + 1]; y2j = y2[j + 1]
            xk = cx[k - j + 1]; yk = cy[k - j + 1]
            sx3  += x2j * xk
            sx2y += x2j * yk
            sxy2 += xyj * yk
            sy3  += y2j * yk
        end

        xk0 = cx[idx]; yk0 = cy[idx]
        pk = (k == 0 ? p[1] : z) + p[2]*xk0 + p[3]*yk0 + p[4]*sx2 + p[5]*sxy + p[6]*sy2 +
             p[7]*sx3 + p[8]*sx2y + p[9]*sxy2 + p[10]*sy3
        qk = (k == 0 ? q[1] : z) + q[2]*xk0 + q[3]*yk0 + q[4]*sx2 + q[5]*sxy + q[6]*sy2 +
             q[7]*sx3 + q[8]*sx2y + q[9]*sxy2 + q[10]*sy3

        ik = inv_bf[idx]
        cx[idx + 1] = pk * ik
        cy[idx + 1] = qk * ik

        j00[idx] = (k == 0 ? px[1] : z) + px[2]*xk0 + px[3]*yk0 + px[4]*sx2 + px[5]*sxy + px[6]*sy2
        j01[idx] = (k == 0 ? py[1] : z) + py[2]*xk0 + py[3]*yk0 + py[4]*sx2 + py[5]*sxy + py[6]*sy2
        j10[idx] = (k == 0 ? qx[1] : z) + qx[2]*xk0 + qx[3]*yk0 + qx[4]*sx2 + qx[5]*sxy + qx[6]*sy2
        j11[idx] = (k == 0 ? qy[1] : z) + qy[2]*xk0 + qy[3]*yk0 + qy[4]*sx2 + qy[5]*sxy + qy[6]*sy2
    end

    v00 = fill(z, order + 1); v01 = fill(z, order + 1)
    v10 = fill(z, order + 1); v11 = fill(z, order + 1)
    v00[1] = BigFloat(1); v11[1] = BigFloat(1)
    for k in 0:(order - 1)
        s00 = z; s01 = z; s10 = z; s11 = z
        for m in 0:k
            a00 = j00[m + 1]; a01 = j01[m + 1]; a10 = j10[m + 1]; a11 = j11[m + 1]
            b00 = v00[k - m + 1]; b01 = v01[k - m + 1]; b10 = v10[k - m + 1]; b11 = v11[k - m + 1]
            s00 += a00 * b00 + a01 * b10
            s01 += a00 * b01 + a01 * b11
            s10 += a10 * b00 + a11 * b10
            s11 += a10 * b01 + a11 * b11
        end
        ik = inv_bf[k + 1]
        v00[k + 2] = s00 * ik
        v01[k + 2] = s01 * ik
        v10[k + 2] = s10 * ik
        v11[k + 2] = s11 * ik
    end

    nx = cx[order + 1]; ny = cy[order + 1]
    a00 = v00[order + 1]; a01 = v01[order + 1]; a10 = v10[order + 1]; a11 = v11[order + 1]
    for k in order:-1:1
        nx = nx * h + cx[k]
        ny = ny * h + cy[k]
        a00 = a00 * h + v00[k]
        a01 = a01 * h + v01[k]
        a10 = a10 * h + v10[k]
        a11 = a11 * h + v11[k]
    end
    return (nx, ny), (a00, a01, a10, a11)
end

function integrate_segment_precond_bf(sys::CubicSystem, x0::NTuple{2, BigFloat}, h_seg::BigFloat, order::Int, max_step::Float64)
    n_steps = max(8, ceil(Int, Float64(h_seg) / max_step))
    h = h_seg / BigFloat(n_steps)
    x, y = x0[1], x0[2]
    v00 = BigFloat(1); v01 = BigFloat(0); v10 = BigFloat(0); v11 = BigFloat(1)
    for _ in 1:n_steps
        (x, y), (a00, a01, a10, a11) = taylor_step_bf_var(sys, x, y, h, order)
        nv00 = a00 * v00 + a01 * v10
        nv01 = a00 * v01 + a01 * v11
        nv10 = a10 * v00 + a11 * v10
        nv11 = a10 * v01 + a11 * v11
        v00, v01, v10, v11 = nv00, nv01, nv10, nv11
    end
    f_end = eval_rhs_bf(sys, x, y)
    return (x, y), (v00, v01, v10, v11), f_end
end

function invert_matrix_bf(A::Matrix{BigFloat})
    n = size(A, 1)
    M = zeros(BigFloat, n, 2 * n)
    for i in 1:n
        for j in 1:n
            M[i, j] = A[i, j]
        end
        M[i, n + i] = BigFloat(1)
    end
    for col in 1:n
        piv = col
        best = abs(M[col, col])
        for r in (col + 1):n
            v = abs(M[r, col])
            if v > best
                best = v
                piv = r
            end
        end
        if best == 0
            error("Singular multi-shooting Jacobian DF(u0)")
        end
        if piv != col
            for j in col:(2 * n)
                M[col, j], M[piv, j] = M[piv, j], M[col, j]
            end
        end
        inv_diag = BigFloat(1) / M[col, col]
        for j in col:(2 * n)
            M[col, j] *= inv_diag
        end
        for r in 1:n
            if r != col
                f = M[r, col]
                if f != 0
                    for j in col:(2 * n)
                        M[r, j] -= f * M[col, j]
                    end
                end
            end
        end
    end
    return M[:, (n + 1):(2 * n)]
end

function build_preconditioner_bf(sys::CubicSystem, nodes_str, T_str::String, pn_str, M::Int, order::Int, max_step::Float64)
    setprecision(BigFloat, sys.bf_prec)
    dim = 2 * M + 1
    M_bf = BigFloat(M)
    T_bf = parse(BigFloat, T_str)
    h_seg = T_bf / M_bf
    pn_bf = (parse(BigFloat, pn_str[1]), parse(BigFloat, pn_str[2]))

    J = zeros(BigFloat, dim, dim)
    for k in 1:M
        xk = (parse(BigFloat, nodes_str[k][1]), parse(BigFloat, nodes_str[k][2]))
        _, Vk, f_end = integrate_segment_precond_bf(sys, xk, h_seg, order, max_step)
        r0 = 2 * k - 1
        c_next = 2 * ((k % M) + 1) - 1
        J[r0, r0]         = Vk[1]
        J[r0, r0 + 1]     = Vk[2]
        J[r0 + 1, r0]     = Vk[3]
        J[r0 + 1, r0 + 1] = Vk[4]
        J[r0, c_next]         -= BigFloat(1)
        J[r0 + 1, c_next + 1] -= BigFloat(1)
        J[r0, dim]     = f_end[1] / M_bf
        J[r0 + 1, dim] = f_end[2] / M_bf
    end
    J[dim, 1] = pn_bf[1]
    J[dim, 2] = pn_bf[2]

    R = invert_matrix_bf(J)
    R_norm = maximum(Float64(sum(abs(R[i, j]) for j in 1:dim)) for i in 1:dim)
    return R, R_norm
end

# =============================================================================
# Rigorous FLINT-Arb ODE evaluators, Taylor jets, Picard-Lindelof & Lohner QR
# =============================================================================

function eval_rhs_arb(sys::CubicSystem, x::Arb, y::Arb)
    x2 = x * x
    xy = x * y
    y2 = y * y
    x3 = x2 * x
    x2y = x2 * y
    xy2 = xy * y
    y3 = y2 * y
    p = sys.p_arb
    q = sys.q_arb
    vx = p[1] + p[2]*x + p[3]*y + p[4]*x2 + p[5]*xy + p[6]*y2 + p[7]*x3 + p[8]*x2y + p[9]*xy2 + p[10]*y3
    vy = q[1] + q[2]*x + q[3]*y + q[4]*x2 + q[5]*xy + q[6]*y2 + q[7]*x3 + q[8]*x2y + q[9]*xy2 + q[10]*y3
    return (vx, vy)
end

function eval_jac_arb(sys::CubicSystem, x::Arb, y::Arb)
    x2 = x * x
    xy = x * y
    y2 = y * y
    px = sys.px_arb; py = sys.py_arb; qx = sys.qx_arb; qy = sys.qy_arb
    j00 = px[1] + px[2]*x + px[3]*y + px[4]*x2 + px[5]*xy + px[6]*y2
    j01 = py[1] + py[2]*x + py[3]*y + py[4]*x2 + py[5]*xy + py[6]*y2
    j10 = qx[1] + qx[2]*x + qx[3]*y + qx[4]*x2 + qx[5]*xy + qx[6]*y2
    j11 = qy[1] + qy[2]*x + qy[3]*y + qy[4]*x2 + qy[5]*xy + qy[6]*y2
    return (j00, j01, j10, j11)
end

"""
Rigorous Mean-Value (centered-form) enclosure of f(x, y):
    f(B) subset f(m) + Df(B) * (B - m),   m = mid(B).
Eliminates monomial cancellation wrapping near the equilibria (+1, 0) and (-1, 0).
"""
function eval_rhs_centered_arb(sys::CubicSystem, x::Arb, y::Arb)
    mx = arb_mid_arb(x)
    my = arb_mid_arb(y)
    fm = eval_rhs_arb(sys, mx, my)
    J  = eval_jac_arb(sys, x, y)
    dx = x - mx
    dy = y - my
    return (
        fm[1] + J[1] * dx + J[2] * dy,
        fm[2] + J[3] * dx + J[4] * dy,
    )
end

function taylor_jet_arb(sys::CubicSystem, x0::Arb, y0::Arb, order::Int, need_jac::Bool)
    prec = sys.prec
    cx = [Arb(0; prec = prec) for _ in 1:(order + 1)]
    cy = [Arb(0; prec = prec) for _ in 1:(order + 1)]
    cx[1] = x0
    cy[1] = y0

    x2 = [Arb(0; prec = prec) for _ in 1:order]
    xy = [Arb(0; prec = prec) for _ in 1:order]
    y2 = [Arb(0; prec = prec) for _ in 1:order]

    j00 = need_jac ? [Arb(0; prec = prec) for _ in 1:order] : Arb[]
    j01 = need_jac ? [Arb(0; prec = prec) for _ in 1:order] : Arb[]
    j10 = need_jac ? [Arb(0; prec = prec) for _ in 1:order] : Arb[]
    j11 = need_jac ? [Arb(0; prec = prec) for _ in 1:order] : Arb[]

    p = sys.p_arb; q = sys.q_arb
    px = sys.px_arb; py = sys.py_arb; qx = sys.qx_arb; qy = sys.qy_arb
    inv_arb = sys.inv_arb

    sx2  = Arb(0; prec = prec); sxy  = Arb(0; prec = prec); sy2  = Arb(0; prec = prec)
    sx3  = Arb(0; prec = prec); sx2y = Arb(0; prec = prec); sxy2 = Arb(0; prec = prec); sy3 = Arb(0; prec = prec)
    accp = Arb(0; prec = prec); accq = Arb(0; prec = prec)

    for k in 0:(order - 1)
        idx = k + 1
        Arblib.zero!(sx2); Arblib.zero!(sxy); Arblib.zero!(sy2)
        @inbounds for j in 0:k
            xj = cx[j + 1]; yj = cy[j + 1]
            xk = cx[k - j + 1]; yk = cy[k - j + 1]
            Arblib.addmul!(sx2, xj, xk)
            Arblib.addmul!(sxy, xj, yk)
            Arblib.addmul!(sy2, yj, yk)
        end
        x2[idx] = copy(sx2)
        xy[idx] = copy(sxy)
        y2[idx] = copy(sy2)

        Arblib.zero!(sx3); Arblib.zero!(sx2y); Arblib.zero!(sxy2); Arblib.zero!(sy3)
        @inbounds for j in 0:k
            x2j = x2[j + 1]; xyj = xy[j + 1]; y2j = y2[j + 1]
            xk = cx[k - j + 1]; yk = cy[k - j + 1]
            Arblib.addmul!(sx3,  x2j, xk)
            Arblib.addmul!(sx2y, x2j, yk)
            Arblib.addmul!(sxy2, xyj, yk)
            Arblib.addmul!(sy3,  y2j, yk)
        end

        xk0 = cx[idx]; yk0 = cy[idx]
        if k == 0
            Arblib.set!(accp, p[1])
            Arblib.set!(accq, q[1])
        else
            Arblib.zero!(accp)
            Arblib.zero!(accq)
        end
        Arblib.addmul!(accp, p[2], xk0); Arblib.addmul!(accp, p[3], yk0)
        Arblib.addmul!(accp, p[4], sx2); Arblib.addmul!(accp, p[5], sxy); Arblib.addmul!(accp, p[6], sy2)
        Arblib.addmul!(accp, p[7], sx3); Arblib.addmul!(accp, p[8], sx2y); Arblib.addmul!(accp, p[9], sxy2); Arblib.addmul!(accp, p[10], sy3)

        Arblib.addmul!(accq, q[2], xk0); Arblib.addmul!(accq, q[3], yk0)
        Arblib.addmul!(accq, q[4], sx2); Arblib.addmul!(accq, q[5], sxy); Arblib.addmul!(accq, q[6], sy2)
        Arblib.addmul!(accq, q[7], sx3); Arblib.addmul!(accq, q[8], sx2y); Arblib.addmul!(accq, q[9], sxy2); Arblib.addmul!(accq, q[10], sy3)

        ik = inv_arb[idx]
        Arblib.mul!(cx[idx + 1], accp, ik)
        Arblib.mul!(cy[idx + 1], accq, ik)

        if need_jac
            if k == 0
                Arblib.set!(j00[idx], px[1]); Arblib.set!(j01[idx], py[1])
                Arblib.set!(j10[idx], qx[1]); Arblib.set!(j11[idx], qy[1])
            end
            Arblib.addmul!(j00[idx], px[2], xk0); Arblib.addmul!(j00[idx], px[3], yk0)
            Arblib.addmul!(j00[idx], px[4], sx2); Arblib.addmul!(j00[idx], px[5], sxy); Arblib.addmul!(j00[idx], px[6], sy2)

            Arblib.addmul!(j01[idx], py[2], xk0); Arblib.addmul!(j01[idx], py[3], yk0)
            Arblib.addmul!(j01[idx], py[4], sx2); Arblib.addmul!(j01[idx], py[5], sxy); Arblib.addmul!(j01[idx], py[6], sy2)

            Arblib.addmul!(j10[idx], qx[2], xk0); Arblib.addmul!(j10[idx], qx[3], yk0)
            Arblib.addmul!(j10[idx], qx[4], sx2); Arblib.addmul!(j10[idx], qx[5], sxy); Arblib.addmul!(j10[idx], qx[6], sy2)

            Arblib.addmul!(j11[idx], qy[2], xk0); Arblib.addmul!(j11[idx], qy[3], yk0)
            Arblib.addmul!(j11[idx], qy[4], sx2); Arblib.addmul!(j11[idx], qy[5], sxy); Arblib.addmul!(j11[idx], qy[6], sy2)
        end
    end

    return cx, cy, (j00, j01, j10, j11)
end

function var_jet_arb(sys::CubicSystem, jac_jet::NTuple{4, Vector{Arb}}, V0::NTuple{4, Arb}, order::Int)
    prec = sys.prec
    j00, j01, j10, j11 = jac_jet
    v00 = [Arb(0; prec = prec) for _ in 1:(order + 1)]
    v01 = [Arb(0; prec = prec) for _ in 1:(order + 1)]
    v10 = [Arb(0; prec = prec) for _ in 1:(order + 1)]
    v11 = [Arb(0; prec = prec) for _ in 1:(order + 1)]
    v00[1] = V0[1]; v01[1] = V0[2]; v10[1] = V0[3]; v11[1] = V0[4]

    inv_arb = sys.inv_arb
    s00 = Arb(0; prec = prec); s01 = Arb(0; prec = prec)
    s10 = Arb(0; prec = prec); s11 = Arb(0; prec = prec)

    for k in 0:(order - 1)
        Arblib.zero!(s00); Arblib.zero!(s01); Arblib.zero!(s10); Arblib.zero!(s11)
        @inbounds for m in 0:k
            a00 = j00[m + 1]; a01 = j01[m + 1]; a10 = j10[m + 1]; a11 = j11[m + 1]
            b00 = v00[k - m + 1]; b01 = v01[k - m + 1]; b10 = v10[k - m + 1]; b11 = v11[k - m + 1]
            Arblib.addmul!(s00, a00, b00); Arblib.addmul!(s00, a01, b10)
            Arblib.addmul!(s01, a00, b01); Arblib.addmul!(s01, a01, b11)
            Arblib.addmul!(s10, a10, b00); Arblib.addmul!(s10, a11, b10)
            Arblib.addmul!(s11, a10, b01); Arblib.addmul!(s11, a11, b11)
        end
        ik = inv_arb[k + 1]
        Arblib.mul!(v00[k + 2], s00, ik)
        Arblib.mul!(v01[k + 2], s01, ik)
        Arblib.mul!(v10[k + 2], s10, ik)
        Arblib.mul!(v11[k + 2], s11, ik)
    end
    return (v00, v01, v10, v11)
end

"""
Rigorous Picard-Lindelof a priori state enclosure:
Certifies X0 + [0, ubound(h_arb)] * F(B) subset int(B) using strict Arblib.contains_interior.
"""
function find_apriori_state(sys::CubicSystem, X0::NTuple{2, Arb}, h_arb::Arb)
    prec = sys.prec
    h_span = arb_from_interval_arf(Arf(0; prec = prec), arb_ubound_arf(h_arb), prec)
    f0 = eval_rhs_centered_arb(sys, X0[1], X0[2])
    B = (X0[1] + h_span * f0[1], X0[2] + h_span * f0[2])
    B = arb_box_inflate(B, 0.06, 1e-13)
    for it in 1:8
        fB = eval_rhs_centered_arb(sys, B[1], B[2])
        X_new = (X0[1] + h_span * fB[1], X0[2] + h_span * fB[2])
        if arb_contains_interior(B[1], X_new[1]) && arb_contains_interior(B[2], X_new[2])
            return B
        end
        pad = (it == 1) ? 0.15 : 0.45
        B = arb_box_inflate(arb_box_union(B, X_new), pad, 1e-11)
    end
    return nothing
end

"""
Rigorous Picard-Lindelof a priori variational enclosure:
Certifies I_2 + [0, ubound(h_arb)] * Df(B_state) * BV subset int(BV).
"""
function find_apriori_var(sys::CubicSystem, B_state::NTuple{2, Arb}, h_arb::Arb)
    prec = sys.prec
    h_span = arb_from_interval_arf(Arf(0; prec = prec), arb_ubound_arf(h_arb), prec)
    JB = eval_jac_arb(sys, B_state[1], B_state[2])
    I2 = (Arb(1; prec = prec), Arb(0; prec = prec), Arb(0; prec = prec), Arb(1; prec = prec))
    BV = ntuple(i -> arb_inflate(I2[i] + h_span * JB[i], 0.08, 1e-11), 4)
    for it in 1:8
        prod = mat2_mul_arb(JB, BV)
        V_new = ntuple(i -> I2[i] + h_span * prod[i], 4)
        if arb_contains_interior(BV[1], V_new[1]) &&
           arb_contains_interior(BV[2], V_new[2]) &&
           arb_contains_interior(BV[3], V_new[3]) &&
           arb_contains_interior(BV[4], V_new[4])
            return BV
        end
        pad = (it == 1) ? 0.20 : 0.55
        BV = ntuple(i -> arb_inflate(arb_union(BV[i], V_new[i]), pad, 1e-9), 4)
    end
    return nothing
end

function rigorous_step_state_only(sys::CubicSystem, X0::NTuple{2, Arb}, h_arb::Arb, order::Int)
    B = find_apriori_state(sys, X0, h_arb)
    B === nothing && return nothing
    cx, cy, _ = taylor_jet_arb(sys, X0[1], X0[2], order, false)
    bx, by, _ = taylor_jet_arb(sys, B[1], B[2], order + 1, false)
    sx = copy(cx[order + 1])
    sy = copy(cy[order + 1])
    for k in order:-1:1
        sx = sx * h_arb + cx[k]
        sy = sy * h_arb + cy[k]
    end
    h_pow = h_arb^(order + 1)
    rx = bx[order + 2] * h_pow
    ry = by[order + 2] * h_pow
    rem_mag = max(arb_abs_ubound_f64(rx), arb_abs_ubound_f64(ry))
    return (sx + rx, sy + ry), rem_mag
end

function rigorous_lohner_step(sys::CubicSystem, m_pt::NTuple{2, Arb}, X_box::NTuple{2, Arb}, h_arb::Arb, order::Int)
    prec = sys.prec
    B_box = find_apriori_state(sys, X_box, h_arb)
    B_box === nothing && return nothing
    BV = find_apriori_var(sys, B_box, h_arb)
    BV === nothing && return nothing

    mx, my, _      = taylor_jet_arb(sys, m_pt[1], m_pt[2], order, false)
    _,  _,  jac_x  = taylor_jet_arb(sys, X_box[1], X_box[2], order, true)
    bx, by, jac_b  = taylor_jet_arb(sys, B_box[1], B_box[2], order + 1, true)

    I2 = (Arb(1; prec = prec), Arb(0; prec = prec), Arb(0; prec = prec), Arb(1; prec = prec))
    v00, v01, v10, v11 = var_jet_arb(sys, jac_x, I2, order)
    w00, w01, w10, w11 = var_jet_arb(sys, jac_b, BV, order + 1)

    smx = copy(mx[order + 1]); smy = copy(my[order + 1])
    a00 = copy(v00[order + 1]); a01 = copy(v01[order + 1])
    a10 = copy(v10[order + 1]); a11 = copy(v11[order + 1])
    for k in order:-1:1
        smx = smx * h_arb + mx[k]
        smy = smy * h_arb + my[k]
        a00 = a00 * h_arb + v00[k]
        a01 = a01 * h_arb + v01[k]
        a10 = a10 * h_arb + v10[k]
        a11 = a11 * h_arb + v11[k]
    end

    h_pow = h_arb^(order + 1)
    rx  = bx[order + 2] * h_pow
    ry  = by[order + 2] * h_pow
    r00 = w00[order + 2] * h_pow
    r01 = w01[order + 2] * h_pow
    r10 = w10[order + 2] * h_pow
    r11 = w11[order + 2] * h_pow

    rem_state = max(arb_abs_ubound_f64(rx), arb_abs_ubound_f64(ry))
    rem_var = max(
        arb_abs_ubound_f64(r00),
        arb_abs_ubound_f64(r01),
        arb_abs_ubound_f64(r10),
        arb_abs_ubound_f64(r11),
    )
    return (smx + rx, smy + ry), (a00 + r00, a01 + r01, a10 + r10, a11 + r11), B_box, rem_state, rem_var
end

function integrate_segment_point_arb(sys::CubicSystem, x0::NTuple{2, Arb}, h_seg_arb::Arb, order::Int, max_step::Float64, rem_tol::Float64)
    prec = sys.prec
    TICKS = Int64(1) << 40
    h_seg_hi = max(arb_abs_ubound_f64(h_seg_arb), 1e-12)
    dticks = max(Int64(1), min(TICKS >> 1, floor(Int64, TICKS * max_step / h_seg_hi)))
    inv_ord = 1.0 / Float64(order + 1)
    ticks_arb = Arb(TICKS; prec = prec)

    X = x0
    pos = Int64(0)
    wrap_limit = rem_tol * 1e3

    while pos < TICKS
        step_t = min(dticks, TICKS - pos)
        while true
            dtau = Arb(step_t; prec = prec) / ticks_arb
            h_arb = h_seg_arb * dtau
            res = rigorous_step_state_only(sys, X, h_arb, order)
            if res !== nothing
                X_next, rem_mag = res
                if rem_mag <= rem_tol || step_t == 1
                    X = X_next
                    pos += step_t
                    if max(arb_width_f64(X[1]), arb_width_f64(X[2])) > wrap_limit
                        xe, _, _, _ = integrate_segment_lohner_arb(sys, x0, h_seg_arb, order, max_step, rem_tol, 1e-1)
                        return xe
                    end
                    if rem_mag > 0.0
                        fac = clamp((0.35 * rem_tol / rem_mag)^inv_ord, 0.5, 1.8)
                        dticks = max(Int64(1), min(TICKS >> 1, floor(Int64, step_t * fac)))
                    else
                        dticks = min(TICKS >> 1, floor(Int64, step_t * 1.5))
                    end
                    break
                else
                    fac = clamp((0.25 * rem_tol / rem_mag)^inv_ord, 0.25, 0.75)
                    step_t = max(Int64(1), floor(Int64, step_t * fac))
                    dticks = min(dticks, step_t)
                    continue
                end
            end
            if step_t <= 4
                xe, _, _, _ = integrate_segment_lohner_arb(sys, x0, h_seg_arb, order, max_step, rem_tol, 1e-1)
                return xe
            end
            step_t = max(Int64(1), step_t >> 1)
            dticks = min(dticks, step_t)
        end
    end
    return X
end

function integrate_segment_lohner_arb(sys::CubicSystem, X0_box::NTuple{2, Arb}, h_seg_arb::Arb, order::Int, max_step::Float64, rem_state_tol::Float64, rem_var_tol::Float64; max_box_diam::Float64 = Inf)
    prec = sys.prec
    TICKS = Int64(1) << 40
    h_seg_hi = max(arb_abs_ubound_f64(h_seg_arb), 1e-12)
    max_ticks_cap = max(Int64(1), min(TICKS >> 1, floor(Int64, TICKS * max_step / h_seg_hi)))
    dticks = max_ticks_cap
    inv_ord = 1.0 / Float64(order + 1)
    ticks_arb = Arb(TICKS; prec = prec)

    m = (arb_mid_arb(X0_box[1]), arb_mid_arb(X0_box[2]))
    Q = (Arb(1; prec = prec), Arb(0; prec = prec), Arb(0; prec = prec), Arb(1; prec = prec))
    s = (X0_box[1] - m[1], X0_box[2] - m[2])

    V_seg = (Arb(1; prec = prec), Arb(0; prec = prec), Arb(0; prec = prec), Arb(1; prec = prec))
    det_seg = Arb(1; prec = prec)
    tube_boxes = NTuple{2, Arb}[]
    pos = Int64(0)

    while pos < TICKS
        step_t = min(dticks, max_ticks_cap, TICKS - pos)
        Qs = mat2_vec_arb(Q, s)
        X_box = (m[1] + Qs[1], m[2] + Qs[2])

        while true
            dtau = Arb(step_t; prec = prec) / ticks_arb
            h_arb = h_seg_arb * dtau
            res = rigorous_lohner_step(sys, m, X_box, h_arb, order)
            if res !== nothing
                Ym, A_box, B_box, rem_s, rem_v = res
                box_diam = isfinite(max_box_diam) ? max(arb_width_f64(B_box[1]), arb_width_f64(B_box[2])) : 0.0
                if (rem_s <= rem_state_tol && rem_v <= rem_var_tol && box_diam <= max_box_diam) || step_t == 1
                    AQ = mat2_mul_arb(A_box, Q)
                    m_next = (arb_mid_arb(Ym[1]), arb_mid_arb(Ym[2]))
                    e_m = (Ym[1] - m_next[1], Ym[2] - m_next[2])
                    Q_next = gram_schmidt_2x2_arb(AQ, prec)
                    Q_next_inv = mat2_inv_arb(Q_next)
                    T_mat = mat2_mul_arb(Q_next_inv, AQ)
                    e_rot = mat2_vec_arb(Q_next_inv, e_m)
                    Ts = mat2_vec_arb(T_mat, s)
                    s_next = (e_rot[1] + Ts[1], e_rot[2] + Ts[2])

                    m = m_next
                    Q = Q_next
                    s = s_next
                    V_seg = mat2_mul_arb(A_box, V_seg)
                    det_a = A_box[1] * A_box[4] - A_box[2] * A_box[3]
                    det_seg = det_seg * det_a
                    push!(tube_boxes, B_box)
                    pos += step_t

                    ratio = max(rem_s / max(rem_state_tol, 1e-300), rem_v / max(rem_var_tol, 1e-300))
                    fac = ratio > 0.0 ? clamp((0.35 / ratio)^inv_ord, 0.5, 1.8) : 1.5
                    if isfinite(max_box_diam) && box_diam > 0.0
                        fac = min(fac, clamp(0.85 * max_box_diam / box_diam, 0.5, 1.5))
                    end
                    dticks = max(Int64(1), min(max_ticks_cap, floor(Int64, step_t * fac)))
                    break
                elseif box_diam > max_box_diam
                    fac = clamp(0.75 * max_box_diam / box_diam, 0.25, 0.75)
                    step_t = max(Int64(1), floor(Int64, step_t * fac))
                    dticks = min(dticks, step_t)
                    continue
                else
                    ratio = max(rem_s / max(rem_state_tol, 1e-300), rem_v / max(rem_var_tol, 1e-300))
                    fac = clamp((0.25 / ratio)^inv_ord, 0.25, 0.75)
                    step_t = max(Int64(1), floor(Int64, step_t * fac))
                    dticks = min(dticks, step_t)
                    continue
                end
            end
            if step_t == 1
                error("Lohner step failed at minimum dyadic step")
            end
            step_t = max(Int64(1), step_t >> 1)
            dticks = min(dticks, step_t)
        end
    end

    Qs_end = mat2_vec_arb(Q, s)
    X_end = (m[1] + Qs_end[1], m[2] + Qs_end[2])
    return X_end, V_seg, det_seg, tube_boxes
end

# =============================================================================
# Full Single-Cycle Certification Pipeline (Krawczyk + Floquet + Minimal Period)
# =============================================================================

function choose_precision_bits(min_dps::Int)
    raw = max(256, ceil(Int, min_dps * 3.6) + 48)
    return 64 * cld(raw, 64)
end

function verify_cycle(witness_path::AbstractString, cycle_label::AbstractString)
    t0 = time()
    data = load_witness(witness_path)
    sys_dict = data["systems"][1]
    cyc_matches = [c for c in sys_dict["cycles"] if String(c["label"]) == cycle_label]
    @assert length(cyc_matches) == 1 "Cycle '$cycle_label' not found in witness.json"
    cyc_dict = cyc_matches[1]

    min_dps = max(Int(get(sys_dict, "min_dps", 48)), Int(get(cyc_dict, "min_dps", 48)))
    prec = choose_precision_bits(min_dps)
    sys = build_cubic_system(sys_dict, prec)

    M = Int(cyc_dict["m_segments"])
    dim = 2 * M + 1
    nodes_str = [[String(pt[1]), String(pt[2])] for pt in cyc_dict["nodes"]]
    T_str = String(cyc_dict["period"])
    pn_str = [String(cyc_dict["phase_normal"][1]), String(cyc_dict["phase_normal"][2])]
    pp0_str = [String(cyc_dict["phase_p0"][1]), String(cyc_dict["phase_p0"][2])]

    u0_arb = Arb[]
    for k in 1:M
        push!(u0_arb, Arb(nodes_str[k][1]; prec = prec))
        push!(u0_arb, Arb(nodes_str[k][2]; prec = prec))
    end
    T0_arb = Arb(T_str; prec = prec)
    push!(u0_arb, T0_arb)

    pn_arb = (Arb(pn_str[1]; prec = prec), Arb(pn_str[2]; prec = prec))
    pp0_arb = (Arb(pp0_str[1]; prec = prec), Arb(pp0_str[2]; prec = prec))
    M_arb = Arb(M; prec = prec)
    h_seg_arb = T0_arb / M_arb
    T_approx = arb_mid_f64(T0_arb)

    # Step 1: High-precision BigFloat preconditioner R ~ DF(u0)^{-1}
    pre_ord = min_dps >= 90 ? 48 : (min_dps >= 64 ? 36 : 24)
    pre_step = min_dps >= 64 ? min(0.06, T_approx / (M * 12.0)) : min(0.04, T_approx / (M * 12.0))
    R_bf, R_norm = build_preconditioner_bf(sys, nodes_str, T_str, pn_str, M, pre_ord, pre_step)
    R_arb = [Arb(R_bf[i, j]; prec = prec) for i in 1:dim, j in 1:dim]

    # Step 2: Tolerance & step-cap tiers (keep step_cap tight so all 45/45 2D tubes are strictly disjoint!)
    box_diam_cap = Inf
    if R_norm > 1e25
        step_cap = min(0.10, T_approx / (M * 16.0))
        tiers = [
            (46, min(1e-44, 1e-50 / R_norm), 38, min(1e-22, 1e-13 / R_norm)),
            (52, min(1e-48, 1e-54 / R_norm), 42, min(1e-26, 1e-15 / R_norm)),
        ]
    elseif R_norm > 1e13
        pt_ord = R_norm > 1e20 ? 40 : 32
        box_ord = R_norm > 1e20 ? 32 : 26
        step_cap = min(0.10, T_approx / (M * 16.0))
        tiers = [
            (pt_ord, min(1e-20, 1e-44 / R_norm), box_ord, min(1e-10, 1e-12 / R_norm)),
            (pt_ord + 4, min(1e-24, 1e-48 / R_norm), box_ord + 4, min(1e-12, 1e-14 / R_norm)),
        ]
    else
        # Outer cycles: cap spatial tube diameter <= 0.008 so all 2D tubes have crisp separation
        step_cap = min(0.08, T_approx / (M * 20.0))
        box_diam_cap = 0.008
        tiers = [
            (24, min(1e-20, 1e-24 / max(R_norm, 1.0)), 20, min(1e-12, 1e-10 / max(R_norm, 1.0))),
            (28, min(1e-24, 1e-28 / max(R_norm, 1.0)), 24, min(1e-15, 1e-13 / max(R_norm, 1.0))),
        ]
    end

    certified = nothing
    last_err = ""
    r_floor = min(1e-22, 1e-10 / max(R_norm, 1.0))

    for (pt_order, pt_tol, box_order, box_tol) in tiers
        # Evaluate rigorous residual F(u0)
        F0_arb = [Arb(0; prec = prec) for _ in 1:dim]
        for k in 1:M
            xk = (u0_arb[2 * k - 1], u0_arb[2 * k])
            x_end = integrate_segment_point_arb(sys, xk, h_seg_arb, pt_order, step_cap, pt_tol)
            c_next = 2 * ((k % M) + 1) - 1
            F0_arb[2 * k - 1] = x_end[1] - u0_arb[c_next]
            F0_arb[2 * k]     = x_end[2] - u0_arb[c_next + 1]
        end
        F0_arb[dim] = pn_arb[1] * (u0_arb[1] - pp0_arb[1]) + pn_arb[2] * (u0_arb[2] - pp0_arb[2])

        # Sound upper bound on y = ||R * F(u0)||_inf via exact Arf
        y_norm_hi = Arf(0; prec = prec)
        for i in 1:dim
            s = Arb(0; prec = prec)
            for j in 1:dim
                Arblib.addmul!(s, R_arb[i, j], F0_arb[j])
            end
            u = arb_abs_ubound_arf(s)
            if u > y_norm_hi
                y_norm_hi = u
            end
        end

        y_hi_f64 = nextfloat(Float64(y_norm_hi))
        r_f64 = max(y_hi_f64 * 4.0, r_floor)
        if !isfinite(r_f64) || r_f64 > 1e-5
            last_err = "$cycle_label: residual ||R F(u0)||_inf = $y_hi_f64 too large"
            continue
        end

        r_arb = Arb(r_f64; prec = prec)
        @assert Arblib.isexact(r_arb) "Radius Float64 must convert exactly to Arb"
        ball_delta = Arb(0; prec = prec)
        Arblib.add_error!(ball_delta, r_arb)

        B_u = [u0_arb[i] + ball_delta for i in 1:dim]
        B_T = B_u[dim]
        if !Arblib.ispositive(B_T)
            last_err = "$cycle_label: period enclosure not strictly positive"
            continue
        end
        B_h_seg = B_T / M_arb

        V_boxes = NTuple{4, Arb}[]
        f_end_boxes = NTuple{2, Arb}[]
        all_tubes = NTuple{2, Arb}[]
        mu_arb = Arb(1; prec = prec)

        for k in 1:M
            Bk = (B_u[2 * k - 1], B_u[2 * k])
            X_end_k, Vk_arb, det_k, tubes_k = integrate_segment_lohner_arb(
                sys, Bk, B_h_seg, box_order, step_cap, box_tol, box_tol;
                max_box_diam = box_diam_cap,
            )
            push!(V_boxes, Vk_arb)
            push!(f_end_boxes, eval_rhs_centered_arb(sys, X_end_k[1], X_end_k[2]))
            append!(all_tubes, tubes_k)
            mu_arb = mu_arb * det_k
        end

        # Sparse block-cyclic Z = I - R * DF(B) and sound upper bound q_norm_hi >= ||Z||_inf
        q_norm_hi = Arf(0; prec = prec)
        f_scaled = [(f_end_boxes[k][1] / M_arb, f_end_boxes[k][2] / M_arb) for k in 1:M]
        one_arb = Arb(1; prec = prec)

        for i in 1:dim
            row_sum = Arb(0; prec = prec)
            for k in 1:M
                r_v = 2 * k - 1
                k_prev = (k == 1) ? M : (k - 1)
                r_prev = 2 * k_prev - 1
                Vk = V_boxes[k]

                e0 = R_arb[i, r_v] * Vk[1] + R_arb[i, r_v + 1] * Vk[3] - R_arb[i, r_prev]
                e1 = R_arb[i, r_v] * Vk[2] + R_arb[i, r_v + 1] * Vk[4] - R_arb[i, r_prev + 1]
                if k == 1
                    e0 = e0 + R_arb[i, dim] * pn_arb[1]
                    e1 = e1 + R_arb[i, dim] * pn_arb[2]
                end
                z0 = (i == 2 * k - 1) ? (one_arb - e0) : (-e0)
                z1 = (i == 2 * k)     ? (one_arb - e1) : (-e1)
                row_sum = row_sum + Arb(arb_abs_ubound_arf(z0); prec = prec) + Arb(arb_abs_ubound_arf(z1); prec = prec)
            end
            e_last = Arb(0; prec = prec)
            for k in 1:M
                e_last = e_last + R_arb[i, 2 * k - 1] * f_scaled[k][1] + R_arb[i, 2 * k] * f_scaled[k][2]
            end
            z_last = (i == dim) ? (one_arb - e_last) : (-e_last)
            row_sum = row_sum + Arb(arb_abs_ubound_arf(z_last); prec = prec)

            rs_hi = arb_ubound_arf(row_sum)
            if rs_hi > q_norm_hi
                q_norm_hi = rs_hi
            end
        end

        # CRITICAL SOUNDNESS CHECK: strict Arf inequalities on upper bounds!
        lhs_arb = Arb(y_norm_hi; prec = prec) + Arb(q_norm_hi; prec = prec) * r_arb
        lhs_hi = arb_ubound_arf(lhs_arb)
        r_lo = arb_lbound_arf(r_arb)
        one_arf = Arf(1; prec = prec)

        krawczyk_q_ok = (q_norm_hi < one_arf)
        krawczyk_ball_ok = (lhs_hi < r_lo)

        dm_arb = mu_arb - one_arb
        is_unstable = Arblib.ispositive(dm_arb)
        is_stable = Arblib.isnegative(dm_arb) && Arblib.ispositive(mu_arb)
        is_hyp = is_unstable || is_stable

        if krawczyk_q_ok && krawczyk_ball_ok && is_hyp
            certified = (
                B_u = B_u,
                B_T = B_T,
                r_f64 = r_f64,
                y_hi_f64 = y_hi_f64,
                q_hi_f64 = nextfloat(Float64(q_norm_hi)),
                lhs_hi_f64 = nextfloat(Float64(lhs_hi)),
                mu_arb = mu_arb,
                dm_arb = dm_arb,
                stability = is_unstable ? "unstable" : "stable",
                all_tubes = all_tubes,
                pt_order = pt_order,
                box_order = box_order,
            )
            break
        end

        dm_lo_f, dm_hi_f = arb_to_f64_bounds(dm_arb)
        last_err = @sprintf(
            "%s Krawczyk/Floquet failed: q=%.3e (<1:%s), lhs=%.3e (<r=%.3e:%s), rho-1=[%+.3e,%+.3e], ||R||=%.2e",
            cycle_label, nextfloat(Float64(q_norm_hi)), string(krawczyk_q_ok),
            nextfloat(Float64(lhs_hi)), r_f64, string(krawczyk_ball_ok),
            dm_lo_f, dm_hi_f, R_norm
        )
    end

    certified === nothing && error(last_err)

    # Cross-check stability against reference metadata (informational consistency check)
    if haskey(cyc_dict, "reference_metadata") && haskey(cyc_dict["reference_metadata"], "stability")
        ref_stab = String(cyc_dict["reference_metadata"]["stability"])
        @assert certified.stability == ref_stab "Stability mismatch for $cycle_label: got $(certified.stability), reference=$ref_stab"
    end

    # Step 3: Rigorous transversality & minimal-period certification
    B0 = (certified.B_u[1], certified.B_u[2])
    f0_box = eval_rhs_centered_arb(sys, B0[1], B0[2])
    trans0 = pn_arb[1] * f0_box[1] + pn_arb[2] * f0_box[2]
    trans_sign = if Arblib.ispositive(trans0)
        1
    elseif Arblib.isnegative(trans0)
        -1
    else
        error("$cycle_label: transversality n^T f(B0) != 0 not certified")
    end

    tubes = certified.all_tubes
    n_tubes = length(tubes)

    # Maximal monotonic departure prefix [1, m_dep]
    m_dep = 0
    while m_dep < n_tubes
        ft = eval_rhs_centered_arb(sys, tubes[m_dep + 1][1], tubes[m_dep + 1][2])
        tr = pn_arb[1] * ft[1] + pn_arb[2] * ft[2]
        ok = (trans_sign > 0) ? Arblib.ispositive(tr) : Arblib.isnegative(tr)
        !ok && break
        m_dep += 1
    end

    # Maximal monotonic arrival suffix [m_arr, n_tubes]
    m_arr = n_tubes + 1
    while m_arr > m_dep + 1
        ft = eval_rhs_centered_arb(sys, tubes[m_arr - 1][1], tubes[m_arr - 1][2])
        tr = pn_arb[1] * ft[1] + pn_arb[2] * ft[2]
        ok = (trans_sign > 0) ? Arblib.ispositive(tr) : Arblib.isnegative(tr)
        !ok && break
        m_arr -= 1
    end

    if m_dep < 1 || m_arr > n_tubes || m_dep >= m_arr - 1
        error("$cycle_label: minimal-period check failed (m_dep=$m_dep, m_arr=$m_arr, n_tubes=$n_tubes)")
    end

    # Every interior tube box idx in (m_dep + 1):(m_arr - 1) must be strictly disjoint from B0
    for idx in (m_dep + 1):(m_arr - 1)
        if !arb_disjoint_2d(tubes[idx], B0)
            error("$cycle_label: minimal-period check failed: interior tube $idx/$n_tubes overlaps B0")
        end
    end

    elapsed = time() - t0
    dm_lo, dm_hi = arb_to_f64_bounds(certified.dm_arb)
    mu_lo, mu_hi = arb_to_f64_bounds(certified.mu_arb)
    T_lo, T_hi   = arb_to_f64_bounds(certified.B_T)
    b0_xlo, b0_xhi = arb_to_f64_bounds(B0[1])
    b0_ylo, b0_yhi = arb_to_f64_bounds(B0[2])

    tubes_outer = Vector{Vector{Float64}}(undef, n_tubes)
    min_x_lo = Inf
    min_y_lo = Inf
    for idx in 1:n_tubes
        @assert Arblib.ispositive(tubes[idx][1]) "$cycle_label: tube $idx X ball is not strictly positive!"
        @assert Arblib.ispositive(tubes[idx][2]) "$cycle_label: tube $idx Y ball is not strictly positive!"
        xlo, xhi = arb_to_f64_bounds(tubes[idx][1])
        ylo, yhi = arb_to_f64_bounds(tubes[idx][2])
        @assert xlo > 0.0 && ylo > 0.0 "$cycle_label: tube $idx Float64 lower bound not > 0!"
        if xlo < min_x_lo; min_x_lo = xlo; end
        if ylo < min_y_lo; min_y_lo = ylo; end
        tubes_outer[idx] = [xlo, xhi, ylo, yhi]
    end

    return Dict{String, Any}(
        "system_id" => String(sys_dict["id"]),
        "witness_sha256" => EXPECTED_WITNESS_SHA256,
        "index" => Int(cyc_dict["index"]),
        "label" => String(cycle_label),
        "verified" => true,
        "hyperbolic" => true,
        "minimal_period" => true,
        "positive_orthant" => true,
        "min_x_lo" => min_x_lo,
        "min_y_lo" => min_y_lo,
        "precision_bits" => prec,
        "m_segments" => M,
        "pt_order" => certified.pt_order,
        "box_order" => certified.box_order,
        "x0_mid" => arb_mid_f64(B0[1]),
        "y0_mid" => arb_mid_f64(B0[2]),
        "period_mid" => arb_mid_f64(certified.B_T),
        "period_outer" => [T_lo, T_hi],
        "b0_outer" => [b0_xlo, b0_xhi, b0_ylo, b0_yhi],
        "radius" => certified.r_f64,
        "residual_y" => certified.y_hi_f64,
        "contraction_q" => certified.q_hi_f64,
        "krawczyk_lhs" => certified.lhs_hi_f64,
        "floquet_lo" => mu_lo,
        "floquet_hi" => mu_hi,
        "floquet_m1_lo" => dm_lo,
        "floquet_m1_hi" => dm_hi,
        "stability" => certified.stability,
        "transversality_sign" => trans_sign,
        "m_dep" => m_dep,
        "m_arr" => m_arr,
        "n_tubes" => n_tubes,
        "elapsed_sec" => elapsed,
        "tubes_outer" => tubes_outer,
    )
end

# =============================================================================
# Global Pairwise 2D Disjointness Certification (All C(16, 2) = 120 Pairs)
# =============================================================================

struct ExactBox2D
    xlo::Arf
    xhi::Arf
    ylo::Arf
    yhi::Arf
end

function parse_outer_box_arf(b)
    # Apply an extra 1-ULP outward safety margin in Float64 before exact Arf conversion
    # so JSON decimal-to-Float64 parsing can never shrink an enclosure.
    xlo_f = prevfloat(Float64(b[1]))
    xhi_f = nextfloat(Float64(b[2]))
    ylo_f = prevfloat(Float64(b[3]))
    yhi_f = nextfloat(Float64(b[4]))
    @assert isfinite(xlo_f) && isfinite(xhi_f) && isfinite(ylo_f) && isfinite(yhi_f)
    @assert xlo_f <= xhi_f && ylo_f <= yhi_f
    return ExactBox2D(
        Arf(xlo_f; prec = 128),
        Arf(xhi_f; prec = 128),
        Arf(ylo_f; prec = 128),
        Arf(yhi_f; prec = 128),
    )
end

@inline function boxes_strictly_disjoint_arf(a::ExactBox2D, b::ExactBox2D)
    return (a.xhi < b.xlo) || (b.xhi < a.xlo) || (a.yhi < b.ylo) || (b.yhi < a.ylo)
end

function bounding_box_arf(boxes::Vector{ExactBox2D})
    xlo = boxes[1].xlo; xhi = boxes[1].xhi
    ylo = boxes[1].ylo; yhi = boxes[1].yhi
    for k in 2:length(boxes)
        bk = boxes[k]
        if bk.xlo < xlo; xlo = bk.xlo; end
        if bk.xhi > xhi; xhi = bk.xhi; end
        if bk.ylo < ylo; ylo = bk.ylo; end
        if bk.yhi > yhi; yhi = bk.yhi; end
    end
    return ExactBox2D(xlo, xhi, ylo, yhi)
end

function box_l_inf_gap_f64(a::ExactBox2D, b::ExactBox2D)
    gx = 0.0
    if a.xhi < b.xlo
        gx = max(0.0, Float64(b.xlo) - Float64(a.xhi))
    elseif b.xhi < a.xlo
        gx = max(0.0, Float64(a.xlo) - Float64(b.xhi))
    end
    gy = 0.0
    if a.yhi < b.ylo
        gy = max(0.0, Float64(b.ylo) - Float64(a.yhi))
    elseif b.yhi < a.ylo
        gy = max(0.0, Float64(a.ylo) - Float64(b.yhi))
    end
    return max(gx, gy)
end

function verify_pairwise_disjointness(records::AbstractVector{<:AbstractDict})
    n = length(records)
    @assert n == 10 "Expected 10 certified cycles, got $n"

    labels = [String(r["label"]) for r in records]
    @assert sort(labels) == sort(EXPECTED_CYCLE_LABELS) "Cycle label set mismatch: $labels"

    sort!(records, by = r -> Int(r["index"]))

    zero_arf = Arf(0; prec = 128)
    for r in records
        lbl = String(r["label"])
        @assert r["verified"] === true "$lbl not verified"
        @assert r["hyperbolic"] === true "$lbl not hyperbolic"
        @assert r["minimal_period"] === true "$lbl minimal period not certified"
        @assert r["positive_orthant"] === true "$lbl positive-orthant audit not certified"
        @assert Float64(r["contraction_q"]) < 1.0 "$lbl Krawczyk q >= 1"
        @assert Float64(r["krawczyk_lhs"]) < Float64(r["radius"]) "$lbl Krawczyk ball inclusion failed"
        @assert String(r["witness_sha256"]) == EXPECTED_WITNESS_SHA256 "$lbl witness SHA-256 mismatch"
    end

    parsed_tubes = Vector{Vector{ExactBox2D}}(undef, n)
    global_bboxes = Vector{ExactBox2D}(undef, n)
    global_min_x = Inf
    global_min_y = Inf
    for i in 1:n
        raw = records[i]["tubes_outer"]
        @assert length(raw) > 0 "Empty tube list for $(records[i]["label"])"
        parsed_tubes[i] = [parse_outer_box_arf(b) for b in raw]
        for bx in parsed_tubes[i]
            @assert bx.xlo > zero_arf && bx.ylo > zero_arf "Tube box violates strict positivity R_{>0}^2 in $(records[i]["label"])"
        end
        global_bboxes[i] = bounding_box_arf(parsed_tubes[i])
        global_min_x = min(global_min_x, Float64(global_bboxes[i].xlo))
        global_min_y = min(global_min_y, Float64(global_bboxes[i].ylo))
    end

    pairs_checked = 0
    full_tube_disjoint_pairs = 0
    min_pair_gap = Inf
    min_pair_names = ("", "")

    for i in 1:n
        for j in (i + 1):n
            pairs_checked += 1
            if boxes_strictly_disjoint_arf(global_bboxes[i], global_bboxes[j])
                full_tube_disjoint_pairs += 1
                g = box_l_inf_gap_f64(global_bboxes[i], global_bboxes[j])
                if g < min_pair_gap
                    min_pair_gap = g
                    min_pair_names = (String(records[i]["label"]), String(records[j]["label"]))
                end
                continue
            end

            ti = parsed_tubes[i]
            tj = parsed_tubes[j]
            pair_min_gap = Inf
            for ba in ti
                for bb in tj
                    if !boxes_strictly_disjoint_arf(ba, bb)
                        error("2D tube overlap between $(records[i]["label"]) and $(records[j]["label"])!")
                    end
                    g = box_l_inf_gap_f64(ba, bb)
                    if g < pair_min_gap
                        pair_min_gap = g
                    end
                end
            end
            full_tube_disjoint_pairs += 1
            if pair_min_gap < min_pair_gap
                min_pair_gap = pair_min_gap
                min_pair_names = (String(records[i]["label"]), String(records[j]["label"]))
            end
        end
    end

    @assert pairs_checked == 45 && full_tube_disjoint_pairs == 45
    return (
        n_cycles = n,
        pairs_checked = pairs_checked,
        full_tube_disjoint_pairs = full_tube_disjoint_pairs,
        min_pair_gap = min_pair_gap,
        min_pair_names = min_pair_names,
        global_min_x = global_min_x,
        global_min_y = global_min_y,
        max_q = maximum(Float64(r["contraction_q"]) for r in records),
        max_r = maximum(Float64(r["radius"]) for r in records),
    )
end

end # module
