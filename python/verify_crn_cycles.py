#!/usr/bin/env python3
"""
Standalone Read-Only Rigorous Verifier for Planar Polynomial Limit Cycles
using Outward-Rounded Interval Arithmetic (mpmath.iv).

Verification pipeline per limit cycle (read-only certificate checking):
  1. Exact rational polynomial vector field P(x, y), Q(x, y) and exact
     symbolic Jacobian Df(x, y) evaluated in outward-rounded mpmath.iv.
  2. Rigorous order-p Taylor-jet ODE + variational integration with:
       - Picard-Lindelof a priori state enclosure B_state over each step,
       - Picard-Lindelof a priori variational enclosure B_var over each step,
       - Exact order-(p+1) Lagrange remainder enclosures,
       - Exact 2D QR centered-form (Lohner) propagation to suppress wrapping.
  3. Block-cyclic multi-shooting Krawczyk-Banach existence & uniqueness proof:
       q = ||I - R * DF(B)||_inf < 1  and  ||R * F(u0)||_inf + q * r < r.
  4. Rigorous Liouville Floquet multiplier enclosure:
       rho = prod_{k=0}^{M-1} det(V_k(B)), proving strict hyperbolicity
       (rho > 1 unstable, or 0 < rho < 1 stable).
  5. Rigorous minimal-period proof (transversality at node 0 + monotonic
     departure/arrival + tube-box disjointness from node 0 on interior)
     and strict pairwise curve disjointness across all cycles of a system.

Dependencies: Python 3 standard library + mpmath only.
"""

import argparse
import concurrent.futures
import fractions
import glob
import json
import math
import os
import sys
import time
import mpmath
from mpmath import iv, mp


# ---------------------------------------------------------------------------
# Exact outward-rounded interval helpers
# ---------------------------------------------------------------------------

def iv_strict_subset(inner, outer):
    """Return True iff [inner.a, inner.b] is strictly inside (outer.a, outer.b)."""
    return bool(outer.a < inner.a) and bool(inner.b < outer.b)


def iv_disjoint_1d(a, b):
    """Return True iff intervals a and b are strictly disjoint."""
    return bool(a.b < b.a) or bool(b.b < a.a)


def iv_disjoint_2d(box1, box2):
    """Return True iff 2D boxes box1 and box2 are strictly disjoint."""
    return iv_disjoint_1d(box1[0], box2[0]) or iv_disjoint_1d(box1[1], box2[1])


def iv_mag(x):
    """Exact upper bound on |x| as a point iv.mpf."""
    aa = abs(x.a)
    bb = abs(x.b)
    return aa if bool(aa >= bb) else bb


def iv_hull(a, b):
    """Exact interval hull of intervals a and b."""
    lo = a.a if bool(a.a <= b.a) else b.a
    hi = a.b if bool(a.b >= b.b) else b.b
    return iv.mpf([lo, hi])


def iv_hull_2d(b1, b2):
    return [iv_hull(b1[0], b2[0]), iv_hull(b1[1], b2[1])]


def iv_inflate(x, rel_pad, abs_pad):
    """Inflate interval x outward symmetrically around its midpoint."""
    m = x.mid
    rad = x.delta * iv.mpf('0.5') * (iv.mpf(1) + rel_pad) + abs_pad
    r_hi = rad.b
    return iv.mpf([m.a - r_hi, m.b + r_hi])


def iv_box_inflate(box, rel_pad, abs_pad):
    return [iv_inflate(box[0], rel_pad, abs_pad), iv_inflate(box[1], rel_pad, abs_pad)]


def iv_mat2_mul(A, B):
    """Multiply two 2x2 interval matrices stored as [a00, a01, a10, a11]."""
    return [
        A[0] * B[0] + A[1] * B[2],
        A[0] * B[1] + A[1] * B[3],
        A[2] * B[0] + A[3] * B[2],
        A[2] * B[1] + A[3] * B[3],
    ]


def iv_mat2_vec(A, v):
    return [A[0] * v[0] + A[1] * v[1], A[2] * v[0] + A[3] * v[1]]


def iv_mat2_inv(Q):
    """Rigorous interval inverse of a 2x2 matrix Q = [q00, q01, q10, q11]."""
    det = Q[0] * Q[3] - Q[1] * Q[2]
    if bool(det.a <= 0) and bool(det.b >= 0):
        raise ValueError("Singular 2x2 QR frame matrix")
    inv_det = iv.mpf(1) / det
    return [Q[3] * inv_det, -Q[1] * inv_det, -Q[2] * inv_det, Q[0] * inv_det]


def num_mat2_mul(A, B):
    return [
        A[0] * B[0] + A[1] * B[2],
        A[0] * B[1] + A[1] * B[3],
        A[2] * B[0] + A[3] * B[2],
        A[2] * B[1] + A[3] * B[3],
    ]


def gram_schmidt_2x2_float(M):
    """Compute an approximate orthogonal 2x2 frame from float approximations of M."""
    m00 = float(M[0].mid)
    m01 = float(M[1].mid)
    m10 = float(M[2].mid)
    m11 = float(M[3].mid)
    n0 = math.hypot(m00, m10)
    n1 = math.hypot(m01, m11)
    if n1 > n0:
        c0x, c0y = m01, m11
        n0 = n1
    else:
        c0x, c0y = m00, m10
    if n0 < 1e-300 or not math.isfinite(n0):
        return [iv.mpf(1), iv.mpf(0), iv.mpf(0), iv.mpf(1)]
    q00 = c0x / n0
    q10 = c0y / n0
    q01 = -q10
    q11 = q00
    return [iv.mpf(q00), iv.mpf(q01), iv.mpf(q10), iv.mpf(q11)]


# ---------------------------------------------------------------------------
# General planar polynomial vector field (exact rationals -> mpmath.iv)
# ---------------------------------------------------------------------------

def _split_poly_terms(terms, mixed_index):
    """Partition polynomial terms into (const, pure_x, pure_y, mixed_idx)."""
    c0 = None
    px_list = []
    py_list = []
    mx_list = []
    for (a, b, c) in terms:
        if a == 0 and b == 0:
            c0 = c if c0 is None else (c0 + c)
        elif b == 0:
            px_list.append((a, c))
        elif a == 0:
            py_list.append((b, c))
        else:
            mx_list.append((mixed_index[(a, b)], c))
    return (c0, px_list, py_list, mx_list)


def _eval_split_at_k(spec, k, xp, yp, mpow, zero):
    c0, px_list, py_list, mx_list = spec
    s = c0 if (k == 0 and c0 is not None) else zero
    for (a, c) in px_list:
        s = s + c * xp[a][k]
    for (b, c) in py_list:
        s = s + c * yp[b][k]
    for (mi, c) in mx_list:
        s = s + c * mpow[mi][k]
    return s


class PlanarPolySystem:
    """Exact-rational planar polynomial vector field x' = P(x,y), y' = Q(x,y),
    optionally time-rescaled by the globally positive factor D(x,y) = 1 + x^2 + y^2."""

    def __init__(self, p_terms, q_terms, dps, time_scale="unit"):
        self.dps = dps
        self.time_scale = time_scale
        self.rescaled = (time_scale == "inv_1_plus_r2")
        if time_scale not in ("unit", "inv_1_plus_r2"):
            raise ValueError(f"Unsupported time_scale: {time_scale}")
        iv.dps = dps
        mp.dps = dps + 10
        self.p_raw = [(int(t["px"]), int(t["py"]), int(t["num"]), int(t["den"])) for t in p_terms if int(t["num"]) != 0]
        self.q_raw = [(int(t["px"]), int(t["py"]), int(t["num"]), int(t["den"])) for t in q_terms if int(t["num"]) != 0]

        # Exact symbolic partial derivatives
        self.px_raw = [(px - 1, py, num * px, den) for (px, py, num, den) in self.p_raw if px > 0]
        self.py_raw = [(px, py - 1, num * py, den) for (px, py, num, den) in self.p_raw if py > 0]
        self.qx_raw = [(px - 1, py, num * px, den) for (px, py, num, den) in self.q_raw if px > 0]
        self.qy_raw = [(px, py - 1, num * py, den) for (px, py, num, den) in self.q_raw if py > 0]

        def to_iv(terms):
            return [(px, py, iv.mpf(num) / iv.mpf(den)) for (px, py, num, den) in terms]

        def to_f64(terms):
            return [(px, py, float(mp.mpf(num) / mp.mpf(den))) for (px, py, num, den) in terms]

        def to_mp(terms):
            return [(px, py, mp.mpf(num) / mp.mpf(den)) for (px, py, num, den) in terms]

        self.p_iv = to_iv(self.p_raw)
        self.q_iv = to_iv(self.q_raw)
        self.px_iv = to_iv(self.px_raw)
        self.py_iv = to_iv(self.py_raw)
        self.qx_iv = to_iv(self.qx_raw)
        self.qy_iv = to_iv(self.qy_raw)

        self.p_f64 = to_f64(self.p_raw)
        self.q_f64 = to_f64(self.q_raw)
        self.px_f64 = to_f64(self.px_raw)
        self.py_f64 = to_f64(self.py_raw)
        self.qx_f64 = to_f64(self.qx_raw)
        self.qy_f64 = to_f64(self.qy_raw)

        self.p_mp = to_mp(self.p_raw)
        self.q_mp = to_mp(self.q_raw)
        self.px_mp = to_mp(self.px_raw)
        self.py_mp = to_mp(self.py_raw)
        self.qx_mp = to_mp(self.qx_raw)
        self.qy_mp = to_mp(self.qy_raw)

        all_rhs_monos = set((px, py) for (px, py, _, _) in self.p_raw + self.q_raw)
        all_jac_monos = set((px, py) for (px, py, _, _) in self.px_raw + self.py_raw + self.qx_raw + self.qy_raw)
        all_monos = all_rhs_monos | all_jac_monos

        self.max_px = max((a for (a, _) in all_monos), default=0)
        self.max_py = max((b for (_, b) in all_monos), default=0)
        if self.rescaled:
            self.max_px = max(self.max_px, 2)
            self.max_py = max(self.max_py, 2)

        self.mixed_all = sorted((a, b) for (a, b) in all_monos if a >= 1 and b >= 1)
        mixed_all_idx = {pair: idx for idx, pair in enumerate(self.mixed_all)}
        self.mixed_rhs = sorted((a, b) for (a, b) in all_rhs_monos if a >= 1 and b >= 1)
        mixed_rhs_idx = {pair: idx for idx, pair in enumerate(self.mixed_rhs)}

        self.p_spec_rhs = _split_poly_terms(self.p_iv, mixed_rhs_idx)
        self.q_spec_rhs = _split_poly_terms(self.q_iv, mixed_rhs_idx)

        self.p_spec_all = _split_poly_terms(self.p_iv, mixed_all_idx)
        self.q_spec_all = _split_poly_terms(self.q_iv, mixed_all_idx)
        self.px_spec_all = _split_poly_terms(self.px_iv, mixed_all_idx)
        self.py_spec_all = _split_poly_terms(self.py_iv, mixed_all_idx)
        self.qx_spec_all = _split_poly_terms(self.qx_iv, mixed_all_idx)
        self.qy_spec_all = _split_poly_terms(self.qy_iv, mixed_all_idx)

        # Detect identically-zero or constant Jacobian entries for exact zero-op skipping
        def _jac_kind(spec):
            c0, px_l, py_l, mx_l = spec
            if not px_l and not py_l and not mx_l:
                return ("zero", None) if c0 is None else ("const", c0)
            return ("poly", None)

        if self.rescaled:
            self.j_kinds = (("poly", None), ("poly", None), ("poly", None), ("poly", None))
        else:
            self.j_kinds = (
                _jac_kind(self.px_spec_all),
                _jac_kind(self.py_spec_all),
                _jac_kind(self.qx_spec_all),
                _jac_kind(self.qy_spec_all),
            )

        self.p_spec_f64 = _split_poly_terms(self.p_f64, mixed_all_idx)
        self.q_spec_f64 = _split_poly_terms(self.q_f64, mixed_all_idx)
        self.px_spec_f64 = _split_poly_terms(self.px_f64, mixed_all_idx)
        self.py_spec_f64 = _split_poly_terms(self.py_f64, mixed_all_idx)
        self.qx_spec_f64 = _split_poly_terms(self.qx_f64, mixed_all_idx)
        self.qy_spec_f64 = _split_poly_terms(self.qy_f64, mixed_all_idx)

        self.p_spec_mp = _split_poly_terms(self.p_mp, mixed_all_idx)
        self.q_spec_mp = _split_poly_terms(self.q_mp, mixed_all_idx)
        self.px_spec_mp = _split_poly_terms(self.px_mp, mixed_all_idx)
        self.py_spec_mp = _split_poly_terms(self.py_mp, mixed_all_idx)
        self.qx_spec_mp = _split_poly_terms(self.qx_mp, mixed_all_idx)
        self.qy_spec_mp = _split_poly_terms(self.qy_mp, mixed_all_idx)

        self.inv_iv = [iv.mpf(1) / iv.mpf(k + 1) for k in range(64)]
        self.inv_f64 = [1.0 / float(k + 1) for k in range(64)]
        self.inv_mp = [mp.mpf(1) / mp.mpf(k + 1) for k in range(64)]

    # --- Fast non-rigorous integrators ONLY for preconditioner R = DF(u0)^{-1} ---

    def _eval_rhs_num(self, x, y, p_terms, q_terms, zero, one):
        xp = [one] * (self.max_px + 1)
        for a in range(1, self.max_px + 1):
            xp[a] = xp[a - 1] * x
        yp = [one] * (self.max_py + 1)
        for b in range(1, self.max_py + 1):
            yp[b] = yp[b - 1] * y
        vx = zero
        for (px, py, c) in p_terms:
            vx = vx + c * xp[px] * yp[py]
        vy = zero
        for (px, py, c) in q_terms:
            vy = vy + c * xp[px] * yp[py]
        if self.rescaled:
            inv_d = one / (one + x * x + y * y)
            vx = vx * inv_d
            vy = vy * inv_d
        return [vx, vy]

    def _taylor_step_num_var(self, x0, y0, h, order, use_mp=False):
        zero = mp.mpf(0) if use_mp else 0.0
        one = mp.mpf(1) if use_mp else 1.0
        two = mp.mpf(2) if use_mp else 2.0
        inv_tbl = self.inv_mp if use_mp else self.inv_f64
        p_sp = self.p_spec_mp if use_mp else self.p_spec_f64
        q_sp = self.q_spec_mp if use_mp else self.q_spec_f64
        px_sp = self.px_spec_mp if use_mp else self.px_spec_f64
        py_sp = self.py_spec_mp if use_mp else self.py_spec_f64
        qx_sp = self.qx_spec_mp if use_mp else self.qx_spec_f64
        qy_sp = self.qy_spec_mp if use_mp else self.qy_spec_f64

        cx = [zero] * (order + 1)
        cy = [zero] * (order + 1)
        cx[0], cy[0] = x0, y0
        xp = [[zero] * order for _ in range(self.max_px + 1)]
        yp = [[zero] * order for _ in range(self.max_py + 1)]
        xp[0][0] = one
        yp[0][0] = one
        mpow = [[zero] * order for _ in range(len(self.mixed_all))]
        j00 = [zero] * order
        j01 = [zero] * order
        j10 = [zero] * order
        j11 = [zero] * order
        if self.rescaled:
            d_jet = [zero] * order
            u_jet = [zero] * order
            v_jet = [zero] * order
            inv_d0 = zero

        for k in range(order):
            if self.max_px >= 1:
                xp[1][k] = cx[k]
                for a in range(2, self.max_px + 1):
                    pa = xp[a - 1]
                    s = zero
                    for j in range(k + 1):
                        s = s + pa[j] * cx[k - j]
                    xp[a][k] = s
            if self.max_py >= 1:
                yp[1][k] = cy[k]
                for b in range(2, self.max_py + 1):
                    pb = yp[b - 1]
                    s = zero
                    for j in range(k + 1):
                        s = s + pb[j] * cy[k - j]
                    yp[b][k] = s
            for mi, (a, b) in enumerate(self.mixed_all):
                xa = xp[a]
                yb = yp[b]
                s = zero
                for j in range(k + 1):
                    s = s + xa[j] * yb[k - j]
                mpow[mi][k] = s
            ik = inv_tbl[k]
            pk = _eval_split_at_k(p_sp, k, xp, yp, mpow, zero)
            qk = _eval_split_at_k(q_sp, k, xp, yp, mpow, zero)
            pxk = _eval_split_at_k(px_sp, k, xp, yp, mpow, zero)
            pyk = _eval_split_at_k(py_sp, k, xp, yp, mpow, zero)
            qxk = _eval_split_at_k(qx_sp, k, xp, yp, mpow, zero)
            qyk = _eval_split_at_k(qy_sp, k, xp, yp, mpow, zero)
            if self.rescaled:
                dk = (one if k == 0 else zero) + xp[2][k] + yp[2][k]
                d_jet[k] = dk
                if k == 0:
                    inv_d0 = one / dk
                su = pk
                sv = qk
                for j in range(1, k + 1):
                    dj = d_jet[j]
                    su = su - dj * u_jet[k - j]
                    sv = sv - dj * v_jet[k - j]
                uk = su * inv_d0
                vk = sv * inv_d0
                u_jet[k] = uk
                v_jet[k] = vk
                cx[k + 1] = uk * ik
                cy[k + 1] = vk * ik
                xu = yu = xv = yv = zero
                for j in range(k + 1):
                    cxj, cyj = cx[j], cy[j]
                    ukj, vkj = u_jet[k - j], v_jet[k - j]
                    xu = xu + cxj * ukj
                    yu = yu + cyj * ukj
                    xv = xv + cxj * vkj
                    yv = yv + cyj * vkj
                n00 = pxk - two * xu
                n01 = pyk - two * yu
                n10 = qxk - two * xv
                n11 = qyk - two * yv
                for j in range(1, k + 1):
                    dj = d_jet[j]
                    n00 = n00 - dj * j00[k - j]
                    n01 = n01 - dj * j01[k - j]
                    n10 = n10 - dj * j10[k - j]
                    n11 = n11 - dj * j11[k - j]
                j00[k] = n00 * inv_d0
                j01[k] = n01 * inv_d0
                j10[k] = n10 * inv_d0
                j11[k] = n11 * inv_d0
            else:
                cx[k + 1] = pk * ik
                cy[k + 1] = qk * ik
                j00[k] = pxk
                j01[k] = pyk
                j10[k] = qxk
                j11[k] = qyk

        v00 = [zero] * (order + 1)
        v01 = [zero] * (order + 1)
        v10 = [zero] * (order + 1)
        v11 = [zero] * (order + 1)
        v00[0] = one
        v11[0] = one
        for k in range(order):
            s00 = s01 = s10 = s11 = zero
            for m in range(k + 1):
                a00, a01, a10, a11 = j00[m], j01[m], j10[m], j11[m]
                b00, b01, b10, b11 = v00[k - m], v01[k - m], v10[k - m], v11[k - m]
                s00 = s00 + a00 * b00 + a01 * b10
                s01 = s01 + a00 * b01 + a01 * b11
                s10 = s10 + a10 * b00 + a11 * b10
                s11 = s11 + a10 * b01 + a11 * b11
            ik = inv_tbl[k]
            v00[k + 1] = s00 * ik
            v01[k + 1] = s01 * ik
            v10[k + 1] = s10 * ik
            v11[k + 1] = s11 * ik

        nx, ny = cx[order], cy[order]
        a00, a01, a10, a11 = v00[order], v01[order], v10[order], v11[order]
        for k in range(order - 1, -1, -1):
            nx = nx * h + cx[k]
            ny = ny * h + cy[k]
            a00 = a00 * h + v00[k]
            a01 = a01 * h + v01[k]
            a10 = a10 * h + v10[k]
            a11 = a11 * h + v11[k]
        return [nx, ny], [a00, a01, a10, a11]

    def integrate_segment_precond(self, x0, h_seg, use_mp=False, order=12, max_step=0.025):
        n_steps = max(6, int(math.ceil(float(h_seg) / max_step)))
        h = (h_seg / mp.mpf(n_steps)) if use_mp else (float(h_seg) / float(n_steps))
        x, y = x0[0], x0[1]
        one = mp.mpf(1) if use_mp else 1.0
        zero = mp.mpf(0) if use_mp else 0.0
        V = [one, zero, zero, one]
        for _ in range(n_steps):
            pt, A = self._taylor_step_num_var(x, y, h, order, use_mp=use_mp)
            x, y = pt[0], pt[1]
            V = num_mat2_mul(A, V)
        p_t = self.p_mp if use_mp else self.p_f64
        q_t = self.q_mp if use_mp else self.q_f64
        f_end = self._eval_rhs_num(x, y, p_t, q_t, zero, one)
        return [x, y], V, f_end

    # --- Rigorous outward-rounded mpmath.iv evaluators & Taylor jets ---

    def eval_rhs_iv(self, x, y):
        one = iv.mpf(1)
        xp = [one] * (self.max_px + 1)
        for a in range(1, self.max_px + 1):
            xp[a] = xp[a - 1] * x
        yp = [one] * (self.max_py + 1)
        for b in range(1, self.max_py + 1):
            yp[b] = yp[b - 1] * y
        vx = iv.mpf(0)
        for (px, py, c) in self.p_iv:
            vx = vx + c * xp[px] * yp[py]
        vy = iv.mpf(0)
        for (px, py, c) in self.q_iv:
            vy = vy + c * xp[px] * yp[py]
        if self.rescaled:
            inv_d = one / (one + x * x + y * y)
            vx = vx * inv_d
            vy = vy * inv_d
        return [vx, vy]

    def eval_rhs_centered_iv(self, x, y):
        xm = x.mid
        ym = y.mid
        fm = self.eval_rhs_iv(xm, ym)
        J = self.eval_jac_iv(x, y)
        dx = x - xm
        dy = y - ym
        return [
            fm[0] + J[0] * dx + J[1] * dy,
            fm[1] + J[2] * dx + J[3] * dy,
        ]

    def eval_jac_iv(self, x, y):
        one = iv.mpf(1)
        xp = [one] * (self.max_px + 1)
        for a in range(1, self.max_px + 1):
            xp[a] = xp[a - 1] * x
        yp = [one] * (self.max_py + 1)
        for b in range(1, self.max_py + 1):
            yp[b] = yp[b - 1] * y
        j00 = iv.mpf(0)
        for (px, py, c) in self.px_iv:
            j00 = j00 + c * xp[px] * yp[py]
        j01 = iv.mpf(0)
        for (px, py, c) in self.py_iv:
            j01 = j01 + c * xp[px] * yp[py]
        j10 = iv.mpf(0)
        for (px, py, c) in self.qx_iv:
            j10 = j10 + c * xp[px] * yp[py]
        j11 = iv.mpf(0)
        for (px, py, c) in self.qy_iv:
            j11 = j11 + c * xp[px] * yp[py]
        if self.rescaled:
            vx = iv.mpf(0)
            for (px, py, c) in self.p_iv:
                vx = vx + c * xp[px] * yp[py]
            vy = iv.mpf(0)
            for (px, py, c) in self.q_iv:
                vy = vy + c * xp[px] * yp[py]
            inv_d = one / (one + x * x + y * y)
            u = vx * inv_d
            v = vy * inv_d
            two = iv.mpf(2)
            j00 = (j00 - two * x * u) * inv_d
            j01 = (j01 - two * y * u) * inv_d
            j10 = (j10 - two * x * v) * inv_d
            j11 = (j11 - two * y * v) * inv_d
        return [j00, j01, j10, j11]

    def taylor_jet_iv(self, x0, y0, order, need_jac=False):
        zero = iv.mpf(0)
        one = iv.mpf(1)
        two = iv.mpf(2)
        cx = [zero] * (order + 1)
        cy = [zero] * (order + 1)
        cx[0] = x0
        cy[0] = y0

        max_px = self.max_px
        max_py = self.max_py
        xp = [[zero] * order for _ in range(max_px + 1)]
        yp = [[zero] * order for _ in range(max_py + 1)]
        xp[0][0] = one
        yp[0][0] = one

        mixed_list = self.mixed_all if need_jac else self.mixed_rhs
        mpow = [[zero] * order for _ in range(len(mixed_list))]

        p_spec = self.p_spec_all if need_jac else self.p_spec_rhs
        q_spec = self.q_spec_all if need_jac else self.q_spec_rhs
        inv_iv = self.inv_iv

        if need_jac:
            j00 = [zero] * order
            j01 = [zero] * order
            j10 = [zero] * order
            j11 = [zero] * order
            px_spec = self.px_spec_all
            py_spec = self.py_spec_all
            qx_spec = self.qx_spec_all
            qy_spec = self.qy_spec_all

        if self.rescaled:
            d_jet = [zero] * order
            u_jet = [zero] * order
            v_jet = [zero] * order
            inv_d0 = zero

        for k in range(order):
            if max_px >= 1:
                xp[1][k] = cx[k]
                for a in range(2, max_px + 1):
                    prev_a = xp[a - 1]
                    s = zero
                    for j in range(k + 1):
                        s = s + prev_a[j] * cx[k - j]
                    xp[a][k] = s
            if max_py >= 1:
                yp[1][k] = cy[k]
                for b in range(2, max_py + 1):
                    prev_b = yp[b - 1]
                    s = zero
                    for j in range(k + 1):
                        s = s + prev_b[j] * cy[k - j]
                    yp[b][k] = s
            for mi, (a, b) in enumerate(mixed_list):
                xa = xp[a]
                yb = yp[b]
                s = zero
                for j in range(k + 1):
                    s = s + xa[j] * yb[k - j]
                mpow[mi][k] = s

            ik = inv_iv[k]
            pk = _eval_split_at_k(p_spec, k, xp, yp, mpow, zero)
            qk = _eval_split_at_k(q_spec, k, xp, yp, mpow, zero)

            if self.rescaled:
                dk = (one if k == 0 else zero) + xp[2][k] + yp[2][k]
                d_jet[k] = dk
                if k == 0:
                    inv_d0 = one / dk
                su = pk
                sv = qk
                for j in range(1, k + 1):
                    dj = d_jet[j]
                    su = su - dj * u_jet[k - j]
                    sv = sv - dj * v_jet[k - j]
                uk = su * inv_d0
                vk = sv * inv_d0
                u_jet[k] = uk
                v_jet[k] = vk
                cx[k + 1] = uk * ik
                cy[k + 1] = vk * ik

                if need_jac:
                    pxk = _eval_split_at_k(px_spec, k, xp, yp, mpow, zero)
                    pyk = _eval_split_at_k(py_spec, k, xp, yp, mpow, zero)
                    qxk = _eval_split_at_k(qx_spec, k, xp, yp, mpow, zero)
                    qyk = _eval_split_at_k(qy_spec, k, xp, yp, mpow, zero)
                    xu = yu = xv = yv = zero
                    for j in range(k + 1):
                        cxj, cyj = cx[j], cy[j]
                        ukj, vkj = u_jet[k - j], v_jet[k - j]
                        xu = xu + cxj * ukj
                        yu = yu + cyj * ukj
                        xv = xv + cxj * vkj
                        yv = yv + cyj * vkj
                    n00 = pxk - two * xu
                    n01 = pyk - two * yu
                    n10 = qxk - two * xv
                    n11 = qyk - two * yv
                    for j in range(1, k + 1):
                        dj = d_jet[j]
                        n00 = n00 - dj * j00[k - j]
                        n01 = n01 - dj * j01[k - j]
                        n10 = n10 - dj * j10[k - j]
                        n11 = n11 - dj * j11[k - j]
                    j00[k] = n00 * inv_d0
                    j01[k] = n01 * inv_d0
                    j10[k] = n10 * inv_d0
                    j11[k] = n11 * inv_d0
            else:
                cx[k + 1] = pk * ik
                cy[k + 1] = qk * ik

                if need_jac:
                    j00[k] = _eval_split_at_k(px_spec, k, xp, yp, mpow, zero)
                    j01[k] = _eval_split_at_k(py_spec, k, xp, yp, mpow, zero)
                    j10[k] = _eval_split_at_k(qx_spec, k, xp, yp, mpow, zero)
                    j11[k] = _eval_split_at_k(qy_spec, k, xp, yp, mpow, zero)

        if need_jac:
            return cx, cy, (j00, j01, j10, j11)
        return cx, cy

    def var_jet_iv(self, jac_jet, V0, order):
        j00, j01, j10, j11 = jac_jet
        k00, k01, k10, k11 = self.j_kinds
        zero = iv.mpf(0)
        v00 = [zero] * (order + 1)
        v01 = [zero] * (order + 1)
        v10 = [zero] * (order + 1)
        v11 = [zero] * (order + 1)
        v00[0], v01[0], v10[0], v11[0] = V0[0], V0[1], V0[2], V0[3]
        inv_iv = self.inv_iv
        p00 = k00[0] == "poly"
        p01 = k01[0] == "poly"
        p10 = k10[0] == "poly"
        p11 = k11[0] == "poly"
        c00 = k00[1] if k00[0] == "const" else None
        c01 = k01[1] if k01[0] == "const" else None
        c10 = k10[1] if k10[0] == "const" else None
        c11 = k11[1] if k11[0] == "const" else None

        for k in range(order):
            s00 = zero
            s01 = zero
            s10 = zero
            s11 = zero
            if p00:
                for m in range(k + 1):
                    a = j00[m]
                    s00 = s00 + a * v00[k - m]
                    s01 = s01 + a * v01[k - m]
            elif c00 is not None:
                s00 = s00 + c00 * v00[k]
                s01 = s01 + c00 * v01[k]
            if p01:
                for m in range(k + 1):
                    a = j01[m]
                    s00 = s00 + a * v10[k - m]
                    s01 = s01 + a * v11[k - m]
            elif c01 is not None:
                s00 = s00 + c01 * v10[k]
                s01 = s01 + c01 * v11[k]
            if p10:
                for m in range(k + 1):
                    a = j10[m]
                    s10 = s10 + a * v00[k - m]
                    s11 = s11 + a * v01[k - m]
            elif c10 is not None:
                s10 = s10 + c10 * v00[k]
                s11 = s11 + c10 * v01[k]
            if p11:
                for m in range(k + 1):
                    a = j11[m]
                    s10 = s10 + a * v10[k - m]
                    s11 = s11 + a * v11[k - m]
            elif c11 is not None:
                s10 = s10 + c11 * v10[k]
                s11 = s11 + c11 * v11[k]
            ik = inv_iv[k]
            v00[k + 1] = s00 * ik
            v01[k + 1] = s01 * ik
            v10[k + 1] = s10 * ik
            v11[k + 1] = s11 * ik
        return v00, v01, v10, v11

    def find_apriori_state(self, X0, h_iv):
        """Verify Picard-Lindelof inclusion X0 + [0, h_iv.b] * f(B) subset int(B)."""
        h_span = iv.mpf([0, h_iv.b])
        f0 = self.eval_rhs_iv(X0[0], X0[1])
        B = [X0[0] + h_span * f0[0], X0[1] + h_span * f0[1]]
        B = iv_box_inflate(B, iv.mpf('0.06'), iv.mpf('1e-13'))
        for it in range(7):
            fB = self.eval_rhs_iv(B[0], B[1])
            X_new = [X0[0] + h_span * fB[0], X0[1] + h_span * fB[1]]
            if iv_strict_subset(X_new[0], B[0]) and iv_strict_subset(X_new[1], B[1]):
                return B
            pad = iv.mpf('0.15') if it == 0 else iv.mpf('0.45')
            B = iv_box_inflate(iv_hull_2d(B, X_new), pad, iv.mpf('1e-11'))
        return None

    def find_apriori_var(self, B_state, h_iv):
        """Verify Picard-Lindelof inclusion I_2 + [0, h_iv.b] * Df(B_state) * B_V subset int(B_V)."""
        h_span = iv.mpf([0, h_iv.b])
        JB = self.eval_jac_iv(B_state[0], B_state[1])
        I2 = [iv.mpf(1), iv.mpf(0), iv.mpf(0), iv.mpf(1)]
        BV = [I2[i] + h_span * JB[i] for i in range(4)]
        BV = [iv_inflate(BV[i], iv.mpf('0.08'), iv.mpf('1e-11')) for i in range(4)]
        for it in range(7):
            prod = iv_mat2_mul(JB, BV)
            V_new = [I2[i] + h_span * prod[i] for i in range(4)]
            if all(iv_strict_subset(V_new[i], BV[i]) for i in range(4)):
                return BV
            pad = iv.mpf('0.20') if it == 0 else iv.mpf('0.55')
            BV = [iv_inflate(iv_hull(BV[i], V_new[i]), pad, iv.mpf('1e-9')) for i in range(4)]
        return None

    def rigorous_step_state_only(self, X0, h_iv, order):
        """Rigorous state-only Taylor step (for evaluating F(u0) at point seeds)."""
        B = self.find_apriori_state(X0, h_iv)
        if B is None:
            return None
        cx, cy = self.taylor_jet_iv(X0[0], X0[1], order, need_jac=False)
        bx, by = self.taylor_jet_iv(B[0], B[1], order + 1, need_jac=False)
        sx = cx[order]
        sy = cy[order]
        for k in range(order - 1, -1, -1):
            sx = sx * h_iv + cx[k]
            sy = sy * h_iv + cy[k]
        h_pow = h_iv ** (order + 1)
        rx = bx[order + 1] * h_pow
        ry = by[order + 1] * h_pow
        rem_mag = max(float(iv_mag(rx)), float(iv_mag(ry)))
        return [sx + rx, sy + ry], rem_mag

    def rigorous_lohner_step(self, m_pt, X_box, h_iv, order):
        """
        Single rigorous 2D Lohner Taylor + variational step sharing B_box:
        Since m_pt in X_box and phi_t(X_box) subset B_box for t in [0, h],
        (bx[p+1], by[p+1]) * h^(p+1) is a rigorous Lagrange remainder for m_pt too.
        """
        B_box = self.find_apriori_state(X_box, h_iv)
        if B_box is None:
            return None
        BV = self.find_apriori_var(B_box, h_iv)
        if BV is None:
            return None

        mx, my = self.taylor_jet_iv(m_pt[0], m_pt[1], order, need_jac=False)
        _cx, _cy, jac_x = self.taylor_jet_iv(X_box[0], X_box[1], order, need_jac=True)
        bx, by, jac_b = self.taylor_jet_iv(B_box[0], B_box[1], order + 1, need_jac=True)

        I2 = [iv.mpf(1), iv.mpf(0), iv.mpf(0), iv.mpf(1)]
        v00, v01, v10, v11 = self.var_jet_iv(jac_x, I2, order)
        w00, w01, w10, w11 = self.var_jet_iv(jac_b, BV, order + 1)

        smx = mx[order]
        smy = my[order]
        a00, a01, a10, a11 = v00[order], v01[order], v10[order], v11[order]
        for k in range(order - 1, -1, -1):
            smx = smx * h_iv + mx[k]
            smy = smy * h_iv + my[k]
            a00 = a00 * h_iv + v00[k]
            a01 = a01 * h_iv + v01[k]
            a10 = a10 * h_iv + v10[k]
            a11 = a11 * h_iv + v11[k]

        h_pow = h_iv ** (order + 1)
        rx = bx[order + 1] * h_pow
        ry = by[order + 1] * h_pow
        r00 = w00[order + 1] * h_pow
        r01 = w01[order + 1] * h_pow
        r10 = w10[order + 1] * h_pow
        r11 = w11[order + 1] * h_pow

        rem_state = max(float(iv_mag(rx)), float(iv_mag(ry)))
        rem_var = max(
            float(iv_mag(r00)),
            float(iv_mag(r01)),
            float(iv_mag(r10)),
            float(iv_mag(r11)),
        )
        return [smx + rx, smy + ry], [a00 + r00, a01 + r01, a10 + r10, a11 + r11], B_box, rem_state, rem_var

    def integrate_segment_point_iv(self, x0_iv, h_seg_iv, order=14, max_step=0.08, rem_tol=1e-17):
        """
        Rigorous state-only integration over [0, h_seg_iv] using exact dyadic ticks
        in [0, 2^40] (every integer / 2^40 is an exact binary rational).
        If interval wrapping exceeds threshold on a stiff segment, switches cleanly to
        2D QR centered-form (Lohner) propagation for that segment.
        """
        if self.rescaled:
            xe, _, _, _ = self.integrate_segment_lohner_iv(
                x0_iv,
                h_seg_iv,
                order=order,
                max_step=max_step,
                rem_state_tol=rem_tol,
                rem_var_tol=1e-1,
            )
            return xe
        TICKS = 1 << 40
        dticks = max(1, min(TICKS >> 1, int(TICKS * max_step / max(float(h_seg_iv.b), 1e-12))))
        inv_ord = 1.0 / float(order + 1)

        X = [x0_iv[0], x0_iv[1]]
        pos = 0
        while pos < TICKS:
            step_t = min(dticks, TICKS - pos)
            rmag = max(1.0, float(iv_mag(X[0])), float(iv_mag(X[1]))) if self.rescaled else 1.0
            tol_eff = rem_tol * rmag
            wrap_limit = tol_eff * 1e3
            while True:
                dtau = iv.mpf(step_t) / iv.mpf(TICKS)
                h_iv = h_seg_iv * dtau
                res = self.rigorous_step_state_only(X, h_iv, order)
                if res is not None:
                    X_next, rem_mag = res
                    if rem_mag <= tol_eff or step_t == 1:
                        X = X_next
                        pos += step_t
                        if max(float(X[0].delta), float(X[1].delta)) > wrap_limit:
                            xe, _, _, _ = self.integrate_segment_lohner_iv(
                                x0_iv,
                                h_seg_iv,
                                order=order,
                                max_step=max_step,
                                rem_state_tol=rem_tol,
                                rem_var_tol=1e-1,
                            )
                            return xe
                        if rem_mag > 0.0:
                            fac = min(1.8, max(0.5, (0.35 * tol_eff / rem_mag) ** inv_ord))
                            dticks = max(1, min(TICKS >> 1, int(step_t * fac)))
                        else:
                            dticks = min(TICKS >> 1, int(step_t * 1.5))
                        break
                    else:
                        fac = min(0.75, max(0.25, (0.25 * tol_eff / rem_mag) ** inv_ord))
                        step_t = max(1, int(step_t * fac))
                        dticks = min(dticks, step_t)
                        continue
                if step_t <= 4:
                    xe, _, _, _ = self.integrate_segment_lohner_iv(
                        x0_iv,
                        h_seg_iv,
                        order=order,
                        max_step=max_step,
                        rem_state_tol=rem_tol,
                        rem_var_tol=1e-1,
                    )
                    return xe
                step_t = max(1, step_t >> 1)
                dticks = min(dticks, step_t)
        return X

    def integrate_segment_lohner_iv(
        self, X0_box, h_seg_iv, order=10, max_step=0.085, rem_state_tol=1e-9, rem_var_tol=1e-9
    ):
        """
        Rigorous 2D QR centered-form (Lohner) integration of state X0_box and variational
        matrix V over [0, h_seg_iv] using exact dyadic ticks in [0, 2^40].
        """
        TICKS = 1 << 40
        dticks = max(1, min(TICKS >> 1, int(TICKS * max_step / max(float(h_seg_iv.b), 1e-12))))
        inv_ord = 1.0 / float(order + 1)

        m = [X0_box[0].mid, X0_box[1].mid]
        Q = [iv.mpf(1), iv.mpf(0), iv.mpf(0), iv.mpf(1)]
        s = [X0_box[0] - m[0], X0_box[1] - m[1]]

        V_seg = [iv.mpf(1), iv.mpf(0), iv.mpf(0), iv.mpf(1)]
        det_seg = iv.mpf(1)
        tube_boxes = []
        pos = 0

        while pos < TICKS:
            step_t = min(dticks, TICKS - pos)
            Qs = iv_mat2_vec(Q, s)
            X_box = [m[0] + Qs[0], m[1] + Qs[1]]
            rmag = max(1.0, float(iv_mag(m[0])), float(iv_mag(m[1]))) if self.rescaled else 1.0
            s_tol_eff = rem_state_tol * rmag

            while True:
                dtau = iv.mpf(step_t) / iv.mpf(TICKS)
                h_iv = h_seg_iv * dtau
                res = self.rigorous_lohner_step(m, X_box, h_iv, order)
                if res is not None:
                    Ym, A_box, B_box, rem_s, rem_v = res
                    if (rem_s <= s_tol_eff and rem_v <= rem_var_tol) or step_t == 1:
                        AQ = iv_mat2_mul(A_box, Q)
                        m_next = [Ym[0].mid, Ym[1].mid]
                        e_m = [Ym[0] - m_next[0], Ym[1] - m_next[1]]
                        Q_next = gram_schmidt_2x2_float(AQ)
                        Q_next_inv = iv_mat2_inv(Q_next)
                        T_mat = iv_mat2_mul(Q_next_inv, AQ)
                        e_rot = iv_mat2_vec(Q_next_inv, e_m)
                        Ts = iv_mat2_vec(T_mat, s)
                        s_next = [e_rot[0] + Ts[0], e_rot[1] + Ts[1]]

                        m = m_next
                        Q = Q_next
                        s = s_next
                        V_seg = iv_mat2_mul(A_box, V_seg)
                        det_a = A_box[0] * A_box[3] - A_box[1] * A_box[2]
                        det_seg = det_seg * det_a
                        tube_boxes.append(B_box)
                        pos += step_t
                        ratio = max(
                            rem_s / max(s_tol_eff, 1e-300),
                            rem_v / max(rem_var_tol, 1e-300),
                        )
                        if ratio > 0.0:
                            fac = min(1.8, max(0.5, (0.35 / ratio) ** inv_ord))
                            dticks = max(1, min(TICKS >> 1, int(step_t * fac)))
                        else:
                            dticks = min(TICKS >> 1, int(step_t * 1.5))
                        break
                    else:
                        ratio = max(
                            rem_s / max(s_tol_eff, 1e-300),
                            rem_v / max(rem_var_tol, 1e-300),
                        )
                        fac = min(0.75, max(0.25, (0.25 / ratio) ** inv_ord))
                        step_t = max(1, int(step_t * fac))
                        dticks = min(dticks, step_t)
                        continue

                if step_t == 1:
                    raise RuntimeError("Lohner step failed at minimum dyadic step")
                step_t = max(1, step_t >> 1)
                dticks = min(dticks, step_t)

        Qs_end = iv_mat2_vec(Q, s)
        X_end = [m[0] + Qs_end[0], m[1] + Qs_end[1]]
        return X_end, V_seg, det_seg, tube_boxes


# ---------------------------------------------------------------------------
# Block-cyclic multi-shooting Krawczyk-Banach + Floquet + Minimal Period
# ---------------------------------------------------------------------------

def invert_matrix_generic(A, n, one, zero):
    """Gauss-Jordan matrix inversion for float or mpmath.mp preconditioner R."""
    M = [[A[i][j] for j in range(n)] + [one if i == j else zero for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = col
        best = abs(M[col][col])
        for r in range(col + 1, n):
            v = abs(M[r][col])
            if v > best:
                best = v
                piv = r
        if best == 0:
            raise ValueError("Singular multi-shooting Jacobian DF(u0)")
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        inv_diag = one / M[col][col]
        row_c = M[col]
        for j in range(col, 2 * n):
            row_c[j] = row_c[j] * inv_diag
        for r in range(n):
            if r != col:
                f = M[r][col]
                if f != 0:
                    row_r = M[r]
                    for j in range(col, 2 * n):
                        row_r[j] = row_r[j] - f * row_c[j]
    return [[M[i][n + j] for j in range(n)] for i in range(n)]


def build_preconditioner(ode, nodes_str, T_str, pn_str, M, use_mp=False, order=None, max_step=None):
    dim = 2 * M + 1
    zero = mp.mpf(0) if use_mp else 0.0
    one = mp.mpf(1) if use_mp else 1.0
    M_num = mp.mpf(M) if use_mp else float(M)
    T_num = mp.mpf(T_str) if use_mp else float(T_str)
    h_seg = T_num / M_num
    pn_num = [mp.mpf(pn_str[0]), mp.mpf(pn_str[1])] if use_mp else [float(pn_str[0]), float(pn_str[1])]

    J = [[zero] * dim for _ in range(dim)]
    if order is None:
        order = 16 if use_mp else 12
    if max_step is None:
        max_step = 0.025 if use_mp else 0.02
    for k in range(M):
        xk = [mp.mpf(nodes_str[k][0]), mp.mpf(nodes_str[k][1])] if use_mp else [float(nodes_str[k][0]), float(nodes_str[k][1])]
        _, Vk, f_end = ode.integrate_segment_precond(xk, h_seg, use_mp=use_mp, order=order, max_step=max_step)
        r0 = 2 * k
        c_next = 2 * ((k + 1) % M)
        J[r0][r0] = Vk[0]
        J[r0][r0 + 1] = Vk[1]
        J[r0 + 1][r0] = Vk[2]
        J[r0 + 1][r0 + 1] = Vk[3]
        J[r0][c_next] = J[r0][c_next] - one
        J[r0 + 1][c_next + 1] = J[r0 + 1][c_next + 1] - one
        J[r0][dim - 1] = f_end[0] / M_num
        J[r0 + 1][dim - 1] = f_end[1] / M_num
    J[dim - 1][0] = pn_num[0]
    J[dim - 1][1] = pn_num[1]

    R = invert_matrix_generic(J, dim, one, zero)
    R_norm = max(float(sum(abs(R[i][j]) for j in range(dim))) for i in range(dim))
    return R, R_norm


def _pt_seg_worker(args):
    p_terms, q_terms, dps, time_scale, xk_raw, h_raw, pt_order, step_cap, pt_tol = args
    iv.dps = dps
    mp.dps = dps + 10
    ode = PlanarPolySystem(p_terms, q_terms, dps, time_scale=time_scale)
    xk = [iv.make_mpf(xk_raw[0]), iv.make_mpf(xk_raw[1])]
    h_seg = iv.make_mpf(h_raw)
    xe = ode.integrate_segment_point_iv(xk, h_seg, order=pt_order, max_step=step_cap, rem_tol=pt_tol)
    return (xe[0]._mpi_, xe[1]._mpi_)


def _lohner_seg_worker(args):
    p_terms, q_terms, dps, time_scale, bk_raw, bh_raw, box_order, step_cap, box_tol, var_tol = args
    iv.dps = dps
    mp.dps = dps + 10
    ode = PlanarPolySystem(p_terms, q_terms, dps, time_scale=time_scale)
    Bk = [iv.make_mpf(bk_raw[0]), iv.make_mpf(bk_raw[1])]
    B_h_seg = iv.make_mpf(bh_raw)
    X_end_k, Vk_iv, det_k, tubes_k = ode.integrate_segment_lohner_iv(
        Bk, B_h_seg, order=box_order, max_step=step_cap, rem_state_tol=box_tol, rem_var_tol=var_tol
    )
    f_end_k = ode.eval_rhs_iv(X_end_k[0], X_end_k[1])
    return (
        [v._mpi_ for v in Vk_iv],
        [f_end_k[0]._mpi_, f_end_k[1]._mpi_],
        det_k._mpi_,
        [(tb[0]._mpi_, tb[1]._mpi_) for tb in tubes_k],
    )


def verify_single_cycle(sys_dict, cyc_dict, dps=36, seg_workers=1):
    """
    Independently verify one limit cycle in outward-rounded mpmath.iv.
    """
    t0 = time.perf_counter()
    iv.dps = dps
    mp.dps = dps + 10

    time_scale = cyc_dict.get("time_scale", "unit")
    ode = PlanarPolySystem(sys_dict["P"], sys_dict["Q"], dps, time_scale=time_scale)
    M = int(cyc_dict["m_segments"])
    dim = 2 * M + 1

    nodes_str = cyc_dict["nodes"]
    T_str = cyc_dict["period"]
    pn_str = cyc_dict["phase_normal"]
    pp0_str = cyc_dict["phase_p0"]

    u0_iv = []
    for k in range(M):
        u0_iv.extend([iv.mpf(nodes_str[k][0]), iv.mpf(nodes_str[k][1])])
    T0_iv = iv.mpf(T_str)
    u0_iv.append(T0_iv)

    pn_iv = [iv.mpf(pn_str[0]), iv.mpf(pn_str[1])]
    pp0_iv = [iv.mpf(pp0_str[0]), iv.mpf(pp0_str[1])]
    M_iv = iv.mpf(M)
    h_seg_iv = T0_iv / M_iv

    # Step 1: Preconditioner R = DF(u0)^{-1} (direct mpmath.mp for high-precision cycles)
    T_approx_f = float(T0_iv.mid)
    use_mp_direct = (dps >= 60)
    if not use_mp_direct:
        try:
            R_num, R_norm = build_preconditioner(ode, nodes_str, T_str, pn_str, M, use_mp=False)
        except ValueError:
            use_mp_direct = True
            R_norm = 1e30
    if use_mp_direct or R_norm > 1e4:
        if dps >= 84 or (not use_mp_direct and R_norm > 1e24):
            pre_ord = 44
            pre_step = min(0.06, T_approx_f / (M * 12.0))
        elif dps >= 65:
            pre_ord = 34
            pre_step = min(0.06, T_approx_f / (M * 10.0))
        else:
            pre_ord = 24
            pre_step = min(0.04, T_approx_f / (M * 10.0))
        R_num, R_norm = build_preconditioner(
            ode, nodes_str, T_str, pn_str, M, use_mp=True, order=pre_ord, max_step=pre_step
        )
    R_iv = [[iv.mpf(R_num[i][j]) for j in range(dim)] for i in range(dim)]

    # Step 2 + Step 3: Rigorous F(u0) and DF(B) + Krawczyk-Banach (with 1-tier tighter tolerance
    # fallback if a cycle with very small |rho - 1| needs finer remainder control).
    if R_norm > 1e25:
        step_cap = min(0.25, T_approx_f / (M * 10.0))
        tiers = [
            (40, min(1e-38, 1e-38 / R_norm), 30, min(1e-20, 1e-11 / R_norm)),
            (46, min(1e-44, 1e-44 / R_norm), 36, min(1e-24, 1e-14 / R_norm)),
        ]
    elif R_norm > 1e13:
        pt_ord_hi = 36 if R_norm > 1e20 else 30
        box_ord_hi = 28 if R_norm > 1e20 else 24
        step_cap = min(0.25, T_approx_f / (M * 10.0))
        tiers = [
            (pt_ord_hi, min(1e-20, 1e-38 / R_norm), box_ord_hi, min(1e-10, 1e-11 / R_norm)),
            (pt_ord_hi + 4, min(1e-24, 1e-44 / R_norm), box_ord_hi + 4, min(1e-12, 1e-14 / R_norm)),
        ]
    elif ode.rescaled:
        step_cap = 0.6
        tiers = [
            (18, 1e-22, 16, 1e-16),
            (20, 1e-25, 18, 1e-18),
        ]
    else:
        step_cap = min(0.16, T_approx_f / (M * 14.0))
        base_pt_ord = 22 if R_norm > 1e9 else (18 if R_norm > 1e5 else 16)
        base_box_ord = 18 if R_norm > 1e9 else (16 if R_norm > 1e5 else 14)
        tiers = [
            (base_pt_ord, min(1e-20, 1e-24 / max(R_norm, 1.0)), base_box_ord, min(1e-12, 1e-10 / max(R_norm, 1.0))),
            (base_pt_ord + 4, min(1e-24, 1e-28 / max(R_norm, 1.0)), base_box_ord + 4, min(1e-14, 1e-12 / max(R_norm, 1.0))),
        ]

    certified_data = None
    last_err = None
    r_floor = min(1e-22, 1e-10 / max(R_norm, 1.0))
    for (pt_order, pt_tol, box_order, box_tol) in tiers:
        F0_iv = [iv.mpf(0)] * dim
        if seg_workers > 1 and M > 1:
            h_raw = h_seg_iv._mpi_
            pt_jobs = [
                (
                    sys_dict["P"], sys_dict["Q"], dps, time_scale,
                    (u0_iv[2 * k]._mpi_, u0_iv[2 * k + 1]._mpi_),
                    h_raw, pt_order, step_cap, pt_tol,
                )
                for k in range(M)
            ]
            with concurrent.futures.ProcessPoolExecutor(max_workers=min(seg_workers, M)) as ex:
                pt_outs = list(ex.map(_pt_seg_worker, pt_jobs))
            for k, (xe0, xe1) in enumerate(pt_outs):
                c_next = 2 * ((k + 1) % M)
                F0_iv[2 * k] = iv.make_mpf(xe0) - u0_iv[c_next]
                F0_iv[2 * k + 1] = iv.make_mpf(xe1) - u0_iv[c_next + 1]
        else:
            for k in range(M):
                xk = [u0_iv[2 * k], u0_iv[2 * k + 1]]
                x_end = ode.integrate_segment_point_iv(
                    xk, h_seg_iv, order=pt_order, max_step=step_cap, rem_tol=pt_tol
                )
                c_next = 2 * ((k + 1) % M)
                F0_iv[2 * k] = x_end[0] - u0_iv[c_next]
                F0_iv[2 * k + 1] = x_end[1] - u0_iv[c_next + 1]
        F0_iv[dim - 1] = pn_iv[0] * (u0_iv[0] - pp0_iv[0]) + pn_iv[1] * (u0_iv[1] - pp0_iv[1])

        y_norm = iv.mpf(0)
        for i in range(dim):
            s = iv.mpf(0)
            Ri = R_iv[i]
            for j in range(dim):
                s = s + Ri[j] * F0_iv[j]
            m = iv_mag(s)
            if bool(m.b > y_norm.b):
                y_norm = m.b

        y_hi = float(y_norm.b)
        r_float = max(y_hi * 4.0, r_floor)
        if r_float > 1e-5:
            last_err = f"{sys_dict['id']} #{cyc_dict['index']}: residual ||R F(u0)||_inf = {y_hi:.3e} too large"
            continue
        r_iv = iv.mpf(r_float)
        ball_delta = iv.mpf([-r_iv.b, r_iv.b])
        B_u = [u0_iv[i] + ball_delta for i in range(dim)]
        B_T = B_u[dim - 1]
        B_h_seg = B_T / M_iv
        if bool(B_T.a <= 0):
            last_err = "Period enclosure is not strictly positive"
            continue

        V_boxes = []
        f_end_boxes = []
        all_tubes = []
        mu_iv = iv.mpf(1)
        var_tol_eff = max(box_tol, 1e-7) if ode.rescaled else box_tol

        if seg_workers > 1 and M > 1:
            bh_raw = B_h_seg._mpi_
            box_jobs = [
                (
                    sys_dict["P"], sys_dict["Q"], dps, time_scale,
                    (B_u[2 * k]._mpi_, B_u[2 * k + 1]._mpi_),
                    bh_raw, box_order, step_cap, box_tol, var_tol_eff,
                )
                for k in range(M)
            ]
            with concurrent.futures.ProcessPoolExecutor(max_workers=min(seg_workers, M)) as ex:
                box_outs = list(ex.map(_lohner_seg_worker, box_jobs))
            for (vk_s, fe_s, dk_s, tb_s) in box_outs:
                V_boxes.append([iv.make_mpf(p) for p in vk_s])
                f_end_boxes.append([iv.make_mpf(fe_s[0]), iv.make_mpf(fe_s[1])])
                mu_iv = mu_iv * iv.make_mpf(dk_s)
                all_tubes.extend([[iv.make_mpf(p0), iv.make_mpf(p1)] for (p0, p1) in tb_s])
        else:
            for k in range(M):
                Bk = [B_u[2 * k], B_u[2 * k + 1]]
                X_end_k, Vk_iv, det_k, tubes_k = ode.integrate_segment_lohner_iv(
                    Bk,
                    B_h_seg,
                    order=box_order,
                    max_step=step_cap,
                    rem_state_tol=box_tol,
                    rem_var_tol=var_tol_eff,
                )
                V_boxes.append(Vk_iv)
                f_end_boxes.append(ode.eval_rhs_iv(X_end_k[0], X_end_k[1]))
                all_tubes.extend(tubes_k)
                mu_iv = mu_iv * det_k

        # Sparse block-cyclic computation of Z = I - R * DF(B) and q = ||Z||_inf
        q_norm = iv.mpf(0)
        f_scaled = [[f_end_boxes[k][0] / M_iv, f_end_boxes[k][1] / M_iv] for k in range(M)]

        for i in range(dim):
            Ri = R_iv[i]
            row_sum = iv.mpf(0)
            for k in range(M):
                r_v = 2 * k
                r_prev = 2 * ((k - 1) % M)
                Vk = V_boxes[k]
                e0 = Ri[r_v] * Vk[0] + Ri[r_v + 1] * Vk[2] - Ri[r_prev]
                e1 = Ri[r_v] * Vk[1] + Ri[r_v + 1] * Vk[3] - Ri[r_prev + 1]
                if k == 0:
                    e0 = e0 + Ri[dim - 1] * pn_iv[0]
                    e1 = e1 + Ri[dim - 1] * pn_iv[1]
                z0 = (iv.mpf(1) - e0) if (i == 2 * k) else (-e0)
                z1 = (iv.mpf(1) - e1) if (i == 2 * k + 1) else (-e1)
                row_sum = row_sum + iv_mag(z0) + iv_mag(z1)
            e_last = iv.mpf(0)
            for k in range(M):
                e_last = e_last + Ri[2 * k] * f_scaled[k][0] + Ri[2 * k + 1] * f_scaled[k][1]
            z_last = (iv.mpf(1) - e_last) if (i == dim - 1) else (-e_last)
            row_sum = row_sum + iv_mag(z_last)
            if bool(row_sum.b > q_norm.b):
                q_norm = row_sum.b

        lhs = y_norm + q_norm * r_iv
        dm = mu_iv - iv.mpf(1)
        is_hyp = bool(dm.a > 0) or (bool(dm.b < 0) and bool(mu_iv.a > 0))
        if bool(q_norm.b < iv.mpf(1)) and bool(lhs.b < r_iv.a) and is_hyp:
            certified_data = (B_u, B_T, r_float, y_hi, q_norm, mu_iv, dm, all_tubes)
            break
        last_err = (
            f"{sys_dict['id']} #{cyc_dict['index']} Krawczyk/Floquet failed: "
            f"q={float(q_norm.b):.3e}, y={y_hi:.3e}, r={r_float:.3e}, "
            f"rho-1=[{float(dm.a):+.3e},{float(dm.b):+.3e}], ||R||={R_norm:.2e}"
        )

    if certified_data is None:
        raise RuntimeError(last_err)

    B_u, B_T, r_float, y_hi, q_norm, mu_iv, dm, all_tubes = certified_data
    stability = "unstable" if bool(dm.a > 0) else "stable"

    # Step 6: Rigorous non-equilibrium, transversality, and minimal-period check
    B0 = [B_u[0], B_u[1]]
    f0_box = ode.eval_rhs_centered_iv(B0[0], B0[1])
    trans0 = pn_iv[0] * f0_box[0] + pn_iv[1] * f0_box[1]
    if bool(trans0.a > 0):
        trans_sign = 1
    elif bool(trans0.b < 0):
        trans_sign = -1
    else:
        raise RuntimeError("Transversality n^T f(B0) != 0 not certified")

    n_tubes = len(all_tubes)
    # Maximal monotonic-departure prefix [0, m_dep): g'(t) = n^T f(x(t)) has strict sign trans_sign,
    # hence g(t) = n^T (x(t) - p0) != 0 on (0, t_dep] so the orbit cannot return to B0 there.
    m_dep = 0
    while m_dep < n_tubes:
        ft = ode.eval_rhs_centered_iv(all_tubes[m_dep][0], all_tubes[m_dep][1])
        tr = pn_iv[0] * ft[0] + pn_iv[1] * ft[1]
        ok_sign = bool(tr.a > 0) if trans_sign > 0 else bool(tr.b < 0)
        if not ok_sign:
            break
        m_dep += 1

    # Maximal monotonic-arrival suffix (m_arr, n_tubes - 1]: g'(t) has strict sign trans_sign,
    # hence g(t) != 0 on [t_arr, T) so the orbit cannot hit B0 before T there.
    m_arr = n_tubes - 1
    while m_arr >= m_dep:
        ft = ode.eval_rhs_centered_iv(all_tubes[m_arr][0], all_tubes[m_arr][1])
        tr = pn_iv[0] * ft[0] + pn_iv[1] * ft[1]
        ok_sign = bool(tr.a > 0) if trans_sign > 0 else bool(tr.b < 0)
        if not ok_sign:
            break
        m_arr -= 1

    if m_dep == 0 or m_arr == n_tubes - 1 or m_dep > m_arr:
        raise RuntimeError("Minimal-period check failed: insufficient monotonic departure/arrival window")

    # On the interior [m_dep, m_arr], every tube box must be strictly disjoint from B0.
    for idx_t in range(m_dep, m_arr + 1):
        if not iv_disjoint_2d(all_tubes[idx_t], B0):
            raise RuntimeError(
                f"Minimal-period check failed: interior tube box {idx_t}/{n_tubes} intersects B0"
            )

    # STRICT PHYSICAL POSITIVITY AUDIT: every 2D tube box must lie strictly inside R_{>0}^2!
    min_x_lo = math.inf
    min_y_lo = math.inf
    for idx_t, tb in enumerate(all_tubes):
        xlo = math.nextafter(float(tb[0].a), -math.inf)
        ylo = math.nextafter(float(tb[1].a), -math.inf)
        if not (bool(tb[0].a > 0) and bool(tb[1].a > 0) and xlo > 0.0 and ylo > 0.0):
            raise RuntimeError(
                f"Physical positivity check failed at tube box {idx_t}/{n_tubes}: "
                f"X_lo={xlo}, Y_lo={ylo}"
            )
        if xlo < min_x_lo:
            min_x_lo = xlo
        if ylo < min_y_lo:
            min_y_lo = ylo

    elapsed = time.perf_counter() - t0

    def box_to_outer_f64(box):
        return (
            math.nextafter(float(box[0].a), -math.inf),
            math.nextafter(float(box[0].b), math.inf),
            math.nextafter(float(box[1].a), -math.inf),
            math.nextafter(float(box[1].b), math.inf),
        )

    return {
        "index": int(cyc_dict["index"]),
        "label": cyc_dict["label"],
        "time_scale": time_scale,
        "m_segments": M,
        "x0_mid": float(B0[0].mid),
        "y0_mid": float(B0[1].mid),
        "period_mid": float(B_T.mid),
        "radius": r_float,
        "residual": y_hi,
        "contraction": float(q_norm.b),
        "floquet_lo": float(mu_iv.a),
        "floquet_hi": float(mu_iv.b),
        "floquet_m1_lo": float(dm.a),
        "floquet_m1_hi": float(dm.b),
        "stability": stability,
        "min_x_lo": min_x_lo,
        "min_y_lo": min_y_lo,
        "n_tubes": n_tubes,
        "elapsed": elapsed,
        "b0_outer": box_to_outer_f64(B0),
        "period_outer": (
            math.nextafter(float(B_T.a), -math.inf),
            math.nextafter(float(B_T.b), math.inf),
        ),
        "tubes_outer": [box_to_outer_f64(tb) for tb in all_tubes],
    }


def audit_crn_system_exact(sys_dict):
    """Exact rational audit of degree 3, strict R(3) reversibility (15 pairs = 30 reactions),
    single-linkage-class weak reversibility, rate dynamic range, foci, and SOS Lyapunov."""
    p_map = {}
    q_map = {}
    for t in sys_dict["P"]:
        px, py = int(t["px"]), int(t["py"])
        assert px >= 0 and py >= 0 and px + py <= 3
        p_map[(px, py)] = p_map.get((px, py), fractions.Fraction(0)) + fractions.Fraction(int(t["num"]), int(t["den"]))
    for t in sys_dict["Q"]:
        px, py = int(t["px"]), int(t["py"])
        assert px >= 0 and py >= 0 and px + py <= 3
        q_map[(px, py)] = q_map.get((px, py), fractions.Fraction(0)) + fractions.Fraction(int(t["num"]), int(t["den"]))
    assert max(a + b for (a, b), v in p_map.items() if v != 0) == 3
    assert max(a + b for (a, b), v in q_map.items() if v != 0) == 3

    # Exact strict Hars-Toth boundary positivity
    for j in range(4):
        assert p_map.get((0, j), fractions.Fraction(0)) > 0, f"Strict Hars-Toth failed at p_(0,{j})"
        assert q_map.get((j, 0), fractions.Fraction(0)) > 0, f"Strict Hars-Toth failed at q_({j},0)"

    # Exact 15-pair (30 directed reactions) strictly reversible R(3) mass-action algebraic replay
    reactions = sys_dict["reactions"]
    rev_pairs = sys_dict["reversible_pairs"]
    assert len(rev_pairs) == 15 and len(reactions) == 30
    rec_p = {}
    rec_q = {}
    directed_edges = {}
    rates = []
    for rx in reactions:
        ax, ay = int(rx["react_x"]), int(rx["react_y"])
        bx, by = int(rx["prod_x"]), int(rx["prod_y"])
        assert ax >= 0 and ay >= 0 and bx >= 0 and by >= 0
        assert ax + ay <= 3 and bx + by <= 3, f"Reaction {rx['id']} exceeds R(3) molecularity 3"
        assert abs(bx - ax) <= 1 and abs(by - ay) <= 1 and (ax, ay) != (bx, by)
        rate = fractions.Fraction(int(rx["rate_num"]), int(rx["rate_den"]))
        assert rate > 0, f"Reaction {rx['id']} has non-positive rate"
        rates.append(rate)
        directed_edges[((ax, ay), (bx, by))] = rate
        rec_p[(ax, ay)] = rec_p.get((ax, ay), fractions.Fraction(0)) + (bx - ax) * rate
        rec_q[(ax, ay)] = rec_q.get((ax, ay), fractions.Fraction(0)) + (by - ay) * rate
    # Verify exact strict reversibility: every directed edge has its exact positive-rate reverse
    for (u, v), k in directed_edges.items():
        assert (v, u) in directed_edges and directed_edges[(v, u)] > 0, f"Missing reverse edge {v} -> {u}"
    # Verify single strongly connected linkage class over all 10 trimolecular complexes
    all_complexes = {(a, b) for a in range(4) for b in range(4 - a)}
    adj = {c: [] for c in all_complexes}
    for (u, v) in directed_edges:
        adj[u].append(v)
    seen = {(0, 0)}
    stack = [(0, 0)]
    while stack:
        cur = stack.pop()
        for nxt in adj[cur]:
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    assert seen == all_complexes, "Network does not form a single connected linkage class!"
    dr_exact = max(rates) / min(rates)
    assert dr_exact < fractions.Fraction(127, 1), f"Rate dynamic range too large: {float(dr_exact)}"

    for a in range(4):
        for b in range(4 - a):
            assert rec_p.get((a, b), fractions.Fraction(0)) == p_map.get((a, b), fractions.Fraction(0))
            assert rec_q.get((a, b), fractions.Fraction(0)) == q_map.get((a, b), fractions.Fraction(0))

    # Exact rational foci equilibria & strict focus linearizations
    for f in sys_dict["foci"]:
        fx = fractions.Fraction(int(f["x_num"]), int(f["x_den"]))
        fy = fractions.Fraction(int(f["y_num"]), int(f["y_den"]))
        assert fx > 0 and fy > 0
        pv = sum(v * (fx ** a) * (fy ** b) for (a, b), v in p_map.items())
        qv = sum(v * (fx ** a) * (fy ** b) for (a, b), v in q_map.items())
        assert pv == 0 and qv == 0, f"Focus {f['id']} is not an exact equilibrium"
        px = sum(v * a * (fx ** (a - 1)) * (fy ** b) for (a, b), v in p_map.items() if a > 0)
        py = sum(v * b * (fx ** a) * (fy ** (b - 1)) for (a, b), v in p_map.items() if b > 0)
        qx = sum(v * a * (fx ** (a - 1)) * (fy ** b) for (a, b), v in q_map.items() if a > 0)
        qy = sum(v * b * (fx ** a) * (fy ** (b - 1)) for (a, b), v in q_map.items() if b > 0)
        tr = px + qy
        det = px * qy - py * qx
        assert det > 0 and tr * tr - 4 * det < 0
        if f.get("stability") == "attracting":
            assert tr < 0
        elif f.get("stability") == "repelling":
            assert tr > 0
        else:
            assert tr != 0

    # Exact SOS quadratic Lyapunov global trapping audit for V(X,Y) = (X^2+Y^2)/2
    ly = sys_dict["lyapunov_sos"]
    assert ly["a"] == 1 and ly["b"] == 0 and ly["c"] == 1
    eps = fractions.Fraction(int(ly["eps_num"]), int(ly["eps_den"]))
    t_gram = fractions.Fraction(int(ly["gram_t_num"]), int(ly["gram_t_den"]))
    r_star = fractions.Fraction(int(ly["trapping_radius"]))
    A4 = -p_map.get((3, 0), fractions.Fraction(0)) - eps
    A3 = -(p_map.get((2, 1), fractions.Fraction(0)) + q_map.get((3, 0), fractions.Fraction(0)))
    A2 = -(p_map.get((1, 2), fractions.Fraction(0)) + q_map.get((2, 1), fractions.Fraction(0))) - 2 * eps
    A1 = -(p_map.get((0, 3), fractions.Fraction(0)) + q_map.get((1, 2), fractions.Fraction(0)))
    A0 = -q_map.get((0, 3), fractions.Fraction(0)) - eps
    g00, g01, g02 = A4, A3 / 2, t_gram
    g11, g12, g22 = A2 - 2 * t_gram, A1 / 2, A0
    d1 = g00
    d2 = g00 * g11 - g01 * g01
    d3 = g00 * (g11 * g22 - g12 * g12) - g01 * (g01 * g22 - g12 * g02) + g02 * (g01 * g12 - g11 * g02)
    assert d1 > 0 and d2 > 0 and d3 > 0, "SOS Gram matrix is not strictly positive definite"
    c2_20 = p_map.get((1, 0), fractions.Fraction(0))
    c2_11 = p_map.get((0, 1), fractions.Fraction(0)) + q_map.get((1, 0), fractions.Fraction(0))
    c2_02 = q_map.get((0, 1), fractions.Fraction(0))
    assert c2_20 < 0 and c2_11 * c2_11 - 4 * c2_20 * c2_02 < 0, "Quadratic term not negative definite"
    b3 = (
        abs(p_map.get((2, 0), fractions.Fraction(0)))
        + abs(p_map.get((1, 1), fractions.Fraction(0)) + q_map.get((2, 0), fractions.Fraction(0)))
        + abs(p_map.get((0, 2), fractions.Fraction(0)) + q_map.get((1, 1), fractions.Fraction(0)))
        + abs(q_map.get((0, 2), fractions.Fraction(0)))
    )
    b1 = abs(p_map.get((0, 0), fractions.Fraction(0))) + abs(q_map.get((0, 0), fractions.Fraction(0)))
    assert eps * (r_star ** 4) > b3 * (r_star ** 3) + b1 * r_star, "Trapping radius R* bound failed"
    return len(rev_pairs), len(reactions), float(dr_exact), int(r_star)


def _worker_task(args):
    sys_dict, cyc_dict, dps, seg_workers = args
    return sys_dict["id"], verify_single_cycle(sys_dict, cyc_dict, dps=dps, seg_workers=seg_workers)


def boxes_disjoint_outer_f64(a, b):
    """Sound disjointness check on outward-rounded IEEE-754 boxes (xlo, xhi, ylo, yhi)."""
    return (a[1] < b[0]) or (b[1] < a[0]) or (a[3] < b[2]) or (b[3] < a[2])


def box_linf_gap_f64(a, b):
    gx = 0.0
    if a[1] < b[0]:
        gx = max(0.0, b[0] - a[1])
    elif b[1] < a[0]:
        gx = max(0.0, a[0] - b[1])
    gy = 0.0
    if a[3] < b[2]:
        gy = max(0.0, b[2] - a[3])
    elif b[3] < a[2]:
        gy = max(0.0, a[2] - b[3])
    return max(gx, gy)


def verify_pairwise_disjointness(results):
    """
    Rigorous FULL 2D continuous-time tube pairwise disjointness check across all C(K, 2) pairs:
    every tube box of gamma_i is strictly disjoint in 2D from every tube box of gamma_j.
    """
    n = len(results)
    bboxes = []
    for r in results:
        ts = r["tubes_outer"]
        bboxes.append((
            min(b[0] for b in ts),
            max(b[1] for b in ts),
            min(b[2] for b in ts),
            max(b[3] for b in ts),
        ))
    min_pair_gap = math.inf
    min_pair_names = ("", "")
    for i in range(n):
        ti = results[i]["tubes_outer"]
        for j in range(i + 1, n):
            if boxes_disjoint_outer_f64(bboxes[i], bboxes[j]):
                g = box_linf_gap_f64(bboxes[i], bboxes[j])
                if g < min_pair_gap:
                    min_pair_gap = g
                    min_pair_names = (results[i]["label"], results[j]["label"])
                continue
            tj = results[j]["tubes_outer"]
            pair_min = math.inf
            for ba in ti:
                for bb in tj:
                    if not boxes_disjoint_outer_f64(ba, bb):
                        raise RuntimeError(
                            f"2D tube overlap between cycle #{results[i]['index']} "
                            f"({results[i]['label']}) and cycle #{results[j]['index']} ({results[j]['label']})"
                        )
                    g = box_linf_gap_f64(ba, bb)
                    if g < pair_min:
                        pair_min = g
            if pair_min < min_pair_gap:
                min_pair_gap = pair_min
                min_pair_names = (results[i]["label"], results[j]["label"])
    return min_pair_gap, min_pair_names


def main():
    parser = argparse.ArgumentParser(
        description="Standalone read-only mpmath.iv rigorous verifier for planar polynomial limit cycles."
    )
    parser.add_argument(
        "json_path",
        nargs="?",
        default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data", "witness_crn.json"),
        help="Path to exact-rational CRN witness certificate JSON file.",
    )
    parser.add_argument(
        "--dps",
        type=int,
        default=36,
        help="Working decimal precision for mpmath.iv (default: 36 digits ~ 119 bits).",
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=1,
        help="Number of parallel worker processes across cycles (default: 1).",
    )
    parser.add_argument(
        "--seg-workers",
        type=int,
        default=1,
        help="Number of parallel worker processes across segments within a cycle (default: 1).",
    )
    parser.add_argument(
        "--system",
        type=str,
        default=None,
        help="Optional filter: verify only the system with this exact id.",
    )
    parser.add_argument(
        "--cycle",
        type=str,
        default=None,
        help="Optional filter: verify only the cycle with this exact label (e.g., R1, L1, Outer3).",
    )
    parser.add_argument(
        "--export-tubes",
        type=str,
        default=None,
        help="Optional output JSON path to export verified outward-rounded tube boxes for pairwise disjointness checks.",
    )
    parser.add_argument(
        "--check-disjoint",
        type=str,
        default=None,
        help="Directory of exported tube JSON files: verify all expected cycles are present and strictly pairwise disjoint.",
    )
    args = parser.parse_args()

    with open(args.json_path, "r", encoding="ascii") as f:
        data = json.load(f)

    systems = data["systems"]
    if args.system is not None:
        systems = [s for s in systems if s["id"] == args.system]
        if not systems:
            print(f"ERROR: No system with id '{args.system}' found in {args.json_path}")
            sys.exit(1)

    if args.check_disjoint is not None:
        assert len(systems) == 1, "--check-disjoint expects a single target system"
        s = systems[0]
        expected_labels = [c["label"] for c in s["cycles"]]
        json_files = sorted(glob.glob(os.path.join(args.check_disjoint, "**", "*.json"), recursive=True))
        loaded = []
        for jf in json_files:
            with open(jf, "r", encoding="ascii") as fh:
                rec = json.load(fh)
            if rec.get("system_id") == s["id"]:
                loaded.append(rec["result"])
        loaded_labels = sorted(r["label"] for r in loaded)
        if loaded_labels != sorted(expected_labels):
            print(f"ERROR: label mismatch. Expected {sorted(expected_labels)}, got {loaded_labels}")
            sys.exit(1)
        loaded.sort(key=lambda r: r["index"])
        n_pairs_r, n_rx, dr_val, r_star = audit_crn_system_exact(s)
        min_gap, closest_pair = verify_pairwise_disjointness(loaded)
        for r in loaded:
            for tb in r["tubes_outer"]:
                assert tb[0] > 0.0 and tb[2] > 0.0, f"Non-positive tube box in {r['label']}"
        g_min_x = min(r["min_x_lo"] for r in loaded)
        g_min_y = min(r["min_y_lo"] for r in loaded)
        assert g_min_x > 0.0 and g_min_y > 0.0
        n_pairs = len(loaded) * (len(loaded) - 1) // 2
        max_q = max(r["contraction"] for r in loaded)
        max_r = max(r["radius"] for r in loaded)
        print("=" * 78)
        print(f"GLOBAL PAIRWISE DISJOINTNESS & PHYSICAL POSITIVITY AUDIT: {s['name']}")
        print(f"  Exact R(3) CRN replay    : {n_pairs_r} bidirectional pairs ({n_rx} reactions, 1 linkage class, DR={dr_val:.2f}), SOS R* = {r_star}")
        print(f"  Verified distinct cycles : {len(loaded)} / {len(expected_labels)}")
        print(f"  Strictly 2D-disjoint     : {n_pairs} / {n_pairs} (100%, min gap={min_gap:.4e} on {closest_pair[0]} vs {closest_pair[1]})")
        print(f"  Global min (X_lo, Y_lo)  : ({g_min_x:.6f}, {g_min_y:.6f}) > (0, 0)")
        print(f"  Global max Krawczyk q    : {max_q:.3e} (< 1)")
        print(f"  Global max box radius r  : {max_r:.3e}")
        print("=" * 78)
        return

    t_all = time.perf_counter()
    print("=" * 78)
    print("STANDALONE READ-ONLY MPMATH.IV LIMIT CYCLE CERTIFICATE VERIFIER")
    print(f"  Certificate file : {args.json_path}")
    print(f"  mpmath version   : {mpmath.__version__}")
    print(f"  Interval prec    : {args.dps} decimal digits (~{int(args.dps * 3.3219)} bits)")
    print(f"  Worker processes : {args.workers}")
    print("=" * 78)

    tasks = []
    for s in systems:
        sys_min_dps = int(s.get("min_dps", args.dps))
        for c in s["cycles"]:
            if args.cycle is not None and c["label"] != args.cycle:
                continue
            eff_dps = max(args.dps, int(c.get("min_dps", sys_min_dps)))
            tasks.append((s, c, eff_dps, args.seg_workers))
    if args.cycle is not None and not tasks:
        print(f"ERROR: No cycle with label '{args.cycle}' found in {args.json_path}")
        sys.exit(1)

    # Schedule longest-period cycles first so parallel workers stay balanced
    if args.workers > 1:
        tasks.sort(key=lambda item: -float(item[1]["period"]) * int(item[1]["m_segments"]))

    by_sys = {s["id"]: [] for s in systems}
    if args.workers > 1:
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
            for sys_id, res in ex.map(_worker_task, tasks):
                by_sys[sys_id].append(res)
    else:
        for t in tasks:
            sys_id, res = _worker_task(t)
            by_sys[sys_id].append(res)

    total_cycles = 0
    for s in systems:
        sid = s["id"]
        expected = 1 if args.cycle is not None else int(s["expected_cycles"])
        results = sorted(by_sys[sid], key=lambda r: r["index"])
        assert len(results) == expected, f"{sid}: expected {expected} cycles, verified {len(results)}"

        if len(results) > 1:
            verify_pairwise_disjointness(results)

        if args.export_tubes is not None:
            assert len(results) == 1, "--export-tubes requires --cycle to select a single cycle"
            with open(args.export_tubes, "w", encoding="ascii") as ef:
                json.dump({"system_id": sid, "result": results[0]}, ef, ensure_ascii=True)
            print(f"  Exported certified tubes to {args.export_tubes} ({results[0]['n_tubes']} boxes)")

        sys_time = sum(r["elapsed"] for r in results)
        max_q = max(r["contraction"] for r in results)
        max_r = max(r["radius"] for r in results)
        g_min_x = min(r["min_x_lo"] for r in results)
        g_min_y = min(r["min_y_lo"] for r in results)
        n_pairs_r, n_rx, dr_val, r_star = audit_crn_system_exact(s)
        print(f"\n[SYSTEM] {s['name']} ({sid})")
        print(f"  Exact R(3) CRN audit: {n_pairs_r} bidirectional pairs ({n_rx} reactions, 1 linkage class, DR={dr_val:.2f}), SOS R* = {r_star}")
        print(f"  Exact rational terms: P has {len(s['P'])} terms, Q has {len(s['Q'])} terms")
        for r in results:
            tag = "U" if r["stability"] == "unstable" else "S"
            print(
                f"    Cycle #{r['index']:2d} ({r['label']:5s}) | "
                f"x0=({r['x0_mid']:+.9f}, {r['y0_mid']:+.9f}) | T={r['period_mid']:9.7f} | "
                f"q={r['contraction']:.2e} | r={r['radius']:.2e} | "
                f"rho-1 in [{r['floquet_m1_lo']:+.3e}, {r['floquet_m1_hi']:+.3e}] ({tag}) | "
                f"minXY=({r['min_x_lo']:.4f},{r['min_y_lo']:.4f}) | {r['elapsed']:.2f}s"
            )
        print(
            f"  ==> VERIFIED {len(results)}/{expected} HYPERBOLIC, MINIMAL-PERIOD, "
            f"POSITIVE-ORTHANT, STRICTLY PAIRWISE DISJOINT LIMIT CYCLES! "
            f"(minXY=({g_min_x:.4f},{g_min_y:.4f}), max q={max_q:.2e}, max r={max_r:.2e}, cpu={sys_time:.2f}s)"
        )
        total_cycles += len(results)

    wall = time.perf_counter() - t_all
    print("\n" + "=" * 78)
    print(
        f"ALL {len(systems)} SYSTEMS ({total_cycles} LIMIT CYCLES) RIGOROUSLY VERIFIED "
        f"IN {wall:.2f}s WALL TIME!"
    )
    print("=" * 78)


if __name__ == "__main__":
    main()
