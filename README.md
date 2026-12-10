# Ten Certified Limit Cycles in a Globally Dissipative Strictly Reversible Trimolecular Mass-Action Chemical Reaction Network (`R(3) >= 10`, `W(3) >= 10`, `M(3) >= 10`, `S(3) >= 10`)

[![CI](https://github.com/ivan-fr/hilbert16-cubic-reversible-crn-10/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/hilbert16-cubic-reversible-crn-10/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25068585.svg)](https://doi.org/10.5281/zenodo.25068585)
[![HexagonMath](https://img.shields.io/badge/HexagonMath-2612.01130-purple.svg)](https://hexagonmath.org/2612.01130)
[![Preprint PDF](https://img.shields.io/badge/Preprint-PDF-blue.svg)](paper/main.pdf)

**Author:** Ivan Besevic (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))  
**Archive & Preprint:** Zenodo [`10.5281/zenodo.25068585`](https://zenodo.org/records/25068585) (Concept DOI [`10.5281/zenodo.25068584`](https://doi.org/10.5281/zenodo.25068584)) | HexagonMath [`hexagon:2612.01130`](https://hexagonmath.org/2612.01130) | [paper/main.pdf](paper/main.pdf)  
**Acknowledgments:** Developed with research, formalization, and verification assistance from **Google Gemini Neon**.

---

## Main Result

We construct and **triple-certify** an explicit two-species, **single-linkage-class, strictly reversible** mass-action Chemical Reaction Network (CRN) consisting of **15 bidirectional elementary reaction pairs** (**30 directed reactions**) on all 10 planar trimolecular complexes ($\alpha + \beta \le 3$), in which:

- **Every reaction pair is strictly reversible** ($C_a \rightleftharpoons C_b$ with BOTH $k_r^+ \in \mathbb{Q}_{>0}$ and $k_r^- \in \mathbb{Q}_{>0}$), has reactant and product molecularity $\le 3$, and changes each species by at most one molecule ($|\Delta X|, |\Delta Y| \le 1$);
- **Every forward and reverse rate is genuinely macroscopic** — total rate dynamic range across all 30 rates is only **`DR = 126.64`** ($k_{\min} \approx 0.0806$, $k_{\max} \approx 10.2026$, zero tiny-rate perturbation);
- **Global dissipativity** is formally proved in Lean 4 via an exact 3-square $\mathrm{LDL}^T$ Sum-of-Squares (SOS) certificate for the pure Euclidean Lyapunov energy $V(X, Y) = \frac{1}{2}(X^2 + Y^2)$ with exact trapping disk **$X^2 + Y^2 \le 55^2$** ($\dot{V}(X,Y) < 0$ outside);
- **10 strictly hyperbolic, minimal-period, pairwise-disjoint limit cycles** (`6` nested around attracting focus $F_1 = (103/64, 245/128)$ and `4` nested around repelling focus $F_2 = (271/128, 39/32)$) lie **strictly inside the positive concentration orthant $\mathbb{R}_{>0}^2$** ($X_{\mathrm{lo}} \ge 1.5877 > 0$, $Y_{\mathrm{lo}} \ge 1.0667 > 0$).

This establishes simultaneously:
$$R(3) \ge 10, \qquad \mathcal{W}(3) \ge 10, \qquad M(3) \ge 10, \qquad S(3) \ge 10.$$

| Quantity | Craciun & Erban (*J. Math. Biol.* 2025) | Prior Irreversible Record (`hilbert16-cubic-physical-crn`, 2026) | **This Work (Strictly Reversible, Triple-Certified)** |
| --- | :---: | :---: | :---: |
| **$R(3)$** (strictly reversible, mol. $\le 3$) | $\ge 3$ | — *(irreversible)* | **$\ge 10$** (`DR = 126.64`, 1 linkage class) |
| **$\mathcal{W}(3)$** (weakly reversible, mol. $\le 3$) | $\ge 3$ | — *(not weakly reversible)* | **$\ge 10$** (**$3.33\times$ Craciun–Erban**) |
| **$M(3)$** (reactant & product mol. $\le 3$) | $\ge 3$ | $\ge 9$ (`DR = 372.21`) | **$\ge 10$** (**+1 cycle & $2.94\times$ tighter `DR`**) |
| **$S(3)$** (third-order cubic mass-action CRN) | $\ge 6$ | $\ge 9$ | **$\ge 10$** |
| **Global SOS Trapping Disk** | — | $X^2 + Y^2 \le 85^2$ | **$X^2 + Y^2 \le 55^2$** |

We also formalize in pure-kernel Lean 4.36.0 the **15-Pair Strictly Reversible $R(3)$ Interior-Spanning Basis Theorem** (`r3_interior_spanning_basis_theorem`), proving constructively that *every* planar cubic vector field lying in the strict interior of the trimolecular cone $M(3)$ (characterized by 12 strict linear inequalities) admits a single-linkage-class, strictly reversible 15-pair $R(3)$ realization with strictly positive macroscopic forward and reverse rates.

---

## The 15 Strictly Reversible Elementary Reaction Pairs (`RP01`–`RP15`, 30 Directed Reactions)

Every pair satisfies $\mathrm{mol}(C_a) \le 3$, $\mathrm{mol}(C_b) \le 3$, $|\Delta X|, |\Delta Y| \le 1$, and $k_r^+, k_r^- \in \mathbb{Q}_{>0}$ with exact numerators/denominators in [`data/witness_crn.json`](data/witness_crn.json):

| Pair ID | Reaction Pair ($C_a \rightleftharpoons C_b$) | $k_{\mathrm{fwd}}$ (approx.) | $k_{\mathrm{rev}}$ (approx.) |
| :---: | :---: | ---: | ---: |
| `RP01` | $\varnothing \rightleftharpoons X$ | `0.207894` | `7.764444` |
| `RP02` | $X \rightleftharpoons 2X$ | `0.125000` | `0.125000` |
| `RP03` | $2X \rightleftharpoons 3X$ | `7.818836` | `1.691126` |
| `RP04` | $Y \rightleftharpoons X + Y$ | `0.180998` | `0.762842` |
| `RP05` | $X + Y \rightleftharpoons 2X + Y$ | `0.125000` | `0.096450` |
| `RP06` | $2Y \rightleftharpoons X + 2Y$ | `0.117174` | `0.677833` |
| `RP07` | $\varnothing \rightleftharpoons Y$ | `0.230506` | `9.775058` |
| `RP08` | $Y \rightleftharpoons 2Y$ | `0.125000` | `0.125000` |
| `RP09` | $2Y \rightleftharpoons 3Y$ | `10.202582` | `2.002898` |
| `RP10` | $X \rightleftharpoons X + Y$ | `0.167887` | `0.125000` |
| `RP11` | $X + Y \rightleftharpoons X + 2Y$ | `1.491447` | `0.677833` |
| `RP12` | $2X \rightleftharpoons 2X + Y$ | `0.089786` | `0.096450` |
| `RP13` | $3X \rightleftharpoons 2X + Y$ | `0.080565` | `0.125000` |
| `RP14` | $2X + Y \rightleftharpoons X + 2Y$ | `0.265594` | `1.016085` |
| `RP15` | $X + 2Y \rightleftharpoons 3Y$ | `0.125000` | `0.092863` |

---

## Ten Certified Positive-Orthant Limit Cycles (`6 + 4`)

- **6 nested alternating cycles around attracting focus $F_1 = (103/64, 245/128)$:** `F1_1 (U)`, `F1_2 (S)`, `F1_3 (U)`, `F1_4 (S)`, `F1_5 (U)`, `F1_6 (S)` (Floquet gaps $|\rho - 1|$ from `7.47e-26` to `7.49e-21`, reflecting order-6 Bautin unfolding).
- **4 nested alternating cycles around repelling focus $F_2 = (271/128, 39/32)$:** `F2_1 (S)`, `F2_2 (U)`, `F2_3 (S)`, `F2_4 (U)` (Floquet gaps $|\rho - 1|$ from `1.58e-12` to `2.24e-7`).
- **Global strict positive-orthant clearance:** $X_{\mathrm{lo}} \ge 1.5877 > 0$, $Y_{\mathrm{lo}} \ge 1.0667 > 0$ across every certified 2D Picard–Lindelof tube box of all 10 cycles.
- **Global pairwise 2D disjointness:** all $\binom{10}{2} = 45$ pairs strictly disjoint in 2D.

---

## Triple Independent Verification Architecture

All three independent verification engines share the single SHA-256-locked exact rational witness file [`data/witness_crn.json`](data/witness_crn.json) (checksum in [`data/SHA256SUMS`](data/SHA256SUMS)):

1. **Engine 1 — Pure-Kernel Lean 4.36.0 (`lean/`):**
   - [`lean/ReversibleCubicCrn/System.lean`](lean/ReversibleCubicCrn/System.lean): exact degree 3, exact positive equilibria $F_1, F_2$, analytic `HasDerivAt` partials, attracting focus Jacobian at $F_1$, repelling focus Jacobian at $F_2$.
   - [`lean/ReversibleCubicCrn/ReversibleCRN.lean`](lean/ReversibleCubicCrn/ReversibleCRN.lean): strict $R(3)$ bidirectional pairing, molecularity $\le 3$ and single-unit stoichiometry of all 15 pairs (30 directed reactions), rate dynamic range $\mathrm{DR} < 127$, single strongly connected linkage class & weak reversibility $\mathcal{W}(3)$, exact mass-action ODE identity, strict Hars–Toth boundary inwardness, exact 3-square SOS global Lyapunov trapping disk ($X^2 + Y^2 \le 55^2$), and the general 15-Pair $R(3)$ Interior-Spanning Basis Theorem.
   - [`lean/ReversibleCubicCrn/KrawczykBridge.lean`](lean/ReversibleCubicCrn/KrawczykBridge.lean): general-$d$ Krawczyk–Banach existence, uniqueness, and Jacobian regularity theorem.
   - [`lean/CheckAxioms.lean`](lean/CheckAxioms.lean): verifies all 13 master theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`).

2. **Engine 2 — Independent Julia 1.11 + `Arblib.jl` (FLINT-Arb, `julia/`):**
   ```bash
   (cd data && sha256sum -c SHA256SUMS)
   julia --project=julia -e 'using Pkg; Pkg.instantiate()'
   julia --project=julia julia/scripts/audit_witness.jl data/witness_crn.json
   julia --project=julia julia/scripts/verify_cycle.jl --witness data/witness_crn.json --all
   ```

3. **Engine 3 — Independent Pure-Python `mpmath.iv` (`python/`):**
   ```bash
   (cd data && sha256sum -c SHA256SUMS)
   pip install mpmath
   python3 python/verify_crn_cycles.py data/witness_crn.json --workers 4
   ```

## Paper

The full mathematical paper is in [`paper/main.tex`](paper/main.tex) (pure 7-bit ASCII) with compiled PDF at [`paper/main.pdf`](paper/main.pdf).

## License

MIT License — see [`LICENSE`](LICENSE).
