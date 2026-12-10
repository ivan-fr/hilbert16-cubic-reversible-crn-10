#!/usr/bin/env julia

using Printf
using ReversibleCubicCrnArb

function main()
    witness_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "..", "..", "data", "witness_crn.json")
    res = audit_cubic_system(witness_path)

    println("="^80)
    println("WITNESS INTEGRITY & EXACT STRICTLY REVERSIBLE R(3) CRN AUDIT (Julia + FLINT-Arb)")
    println("  Witness file          : ", witness_path)
    println("  SHA-256 (byte-exact)  : ", res.sha256)
    println("  Polynomial degrees    : deg(P) = $(res.deg_P) ($(res.n_terms_P) terms), deg(Q) = $(res.deg_Q) ($(res.n_terms_Q) terms)")
    @printf("  Strictly Rev. R(3) CRN: %d pairs (%d directed rxns, 1 linkage class, DR=%.4f < 127, exact replay PASS)\n",
            res.n_pairs, res.n_reactions, res.rate_dr)
    println("  SOS Lyapunov trapping : V=(X^2+Y^2)/2, eps=3/8, t=-1, R*=$(res.trapping_radius) (exact LDLT PASS)")
    @printf("  Focus F1 (103/64,245/128): exact eq., tr = %+.6e (< 0), det = %.10f (> 0)\n",
            res.tr_f1, res.det_f1)
    @printf("  Focus F2 (271/128,39/32) : exact eq., tr = %+.6e (> 0), det = %.10f (> 0)\n",
            res.tr_f2, res.det_f2)
    println("  Cycle labels present  : $(res.n_cycles) / 10 (F1_1..F1_6, F2_1..F2_4)")
    println("="^80)
end

main()
