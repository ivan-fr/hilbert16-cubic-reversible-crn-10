import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

/-!
# Exact Algebraic & Analytical Verification of the 10-Cycle Strictly Reversible R(3) CRN

This module formalizes in pure-kernel Lean 4.36.0 the exact polynomial structure of our
explicit exact rational planar cubic strictly reversible mass-action Chemical Reaction
Network `(P, Q)` with 10 certified strictly hyperbolic limit cycles in `R_{>0}^2`
(6 nested around `F1 = (103/64, 245/128)` and 4 nested around `F2 = (271/128, 39/32)`):

1. `crn10_exact_degree_3`: Every ray slice `t ↦ P(t u, t v)` and `t ↦ Q(t u, t v)`
   has polynomial degree `<= 3`, with exact degree `= 3` attained by both `P` and `Q`.
2. `crn10_equilibria`: Exact positive-orthant equilibria at `F1` and `F2`.
3. `crn10_hasDerivAt`: Exact `HasDerivAt` partial derivatives `Px, Py, Qx, Qy`.
4. `crn10_focus1_attracting`: Exact Jacobian at `F1` has `tr < 0`, `det > 0`, `tr^2 - 4 det < 0`.
5. `crn10_focus2_repelling`: Exact Jacobian at `F2` has `tr > 0`, `det > 0`, `tr^2 - 4 det < 0`.
-/

namespace ReversibleCubicCrn

open Polynomial

noncomputable def p00 : ℝ := (37979764980584346645480470563168298561728120595 : ℝ) / (182687704666362864775460604089535377456991567872 : ℝ)
noncomputable def p10 : ℝ := (-454441008918906129451328610089186444416167603704456879737261 : ℝ) / (59486137107263600899980189228552275649517781179038577983488 : ℝ)
noncomputable def p01 : ℝ := (264528492017749622390522346489468910539951741445 : ℝ) / (1461501637330902918203684832716283019655932542976 : ℝ)
noncomputable def p20 : ℝ := (11244553837715776654447882629109848384277689520729 : ℝ) / (1461501637330902918203684832716283019655932542976 : ℝ)
noncomputable def p11 : ℝ := (-592855414951657683594409717689350235373478806919874267357 : ℝ) / (929470892300993764062190456696129307023715330922477780992 : ℝ)
noncomputable def p02 : ℝ := (171249735346590709723995706412611380554903969167 : ℝ) / (1461501637330902918203684832716283019655932542976 : ℝ)
noncomputable def p30 : ℝ := (-2589329138610400001220027085976642816245408600829 : ℝ) / (1461501637330902918203684832716283019655932542976 : ℝ)
noncomputable def p21 : ℝ := (-86610076860166027028930051818158993159918330543 : ℝ) / (365375409332725729550921208179070754913983135744 : ℝ)
noncomputable def p12 : ℝ := (311667651734265320781154170715244453129739416019 : ℝ) / (1461501637330902918203684832716283019655932542976 : ℝ)
noncomputable def p03 : ℝ := (135719372084491462345853789834010378846090164535 : ℝ) / (1461501637330902918203684832716283019655932542976 : ℝ)

noncomputable def q00 : ℝ := (336884231405472109437410241418159812266080630499 : ℝ) / (1461501637330902918203684832716283019655932542976 : ℝ)
noncomputable def q10 : ℝ := (245367745501139200162845939147987659939974644697 : ℝ) / (1461501637330902918203684832716283019655932542976 : ℝ)
noncomputable def q01 : ℝ := (-22079023468339737693828338805305882967555555719065329260593 : ℝ) / (2287967952027120006502188413190813163980789423822549811200 : ℝ)
noncomputable def q20 : ℝ := (32805668685679377271976174023125868139418354231 : ℝ) / (365375409332725729550921208179070754913983135744 : ℝ)
noncomputable def q11 : ℝ := (48849780502104292398116354087026997624937900458806137091 : ℝ) / (35749499250423750101596693956106455687199834747227340800 : ℝ)
noncomputable def q02 : ℝ := (7364201442400397256872078155613884887438778412761 : ℝ) / (730750818665451459101842416358141509827966271488 : ℝ)
noncomputable def q30 : ℝ := (117745699812467000381350180616906390072242406675 : ℝ) / (1461501637330902918203684832716283019655932542976 : ℝ)
noncomputable def q21 : ℝ := (16129297157474743596829058797865953403254657579 : ℝ) / (365375409332725729550921208179070754913983135744 : ℝ)
noncomputable def q12 : ℝ := (-573244019048417768242470968515818591280438643861 : ℝ) / (365375409332725729550921208179070754913983135744 : ℝ)
noncomputable def q03 : ℝ := (-1531479020728506378610513542730631913052405127991 : ℝ) / (730750818665451459101842416358141509827966271488 : ℝ)

/-- Exact planar cubic vector field `P(x, y)` (total degree 3). -/
noncomputable def P (x y : ℝ) : ℝ :=
  p00 + p10 * x + p01 * y + p20 * x ^ 2 + p11 * x * y + p02 * y ^ 2 +
  p30 * x ^ 3 + p21 * x ^ 2 * y + p12 * x * y ^ 2 + p03 * y ^ 3

/-- Exact planar cubic vector field `Q(x, y)` (total degree 3). -/
noncomputable def Q (x y : ℝ) : ℝ :=
  q00 + q10 * x + q01 * y + q20 * x ^ 2 + q11 * x * y + q02 * y ^ 2 +
  q30 * x ^ 3 + q21 * x ^ 2 * y + q12 * x * y ^ 2 + q03 * y ^ 3

/-- Homogeneous slice of `P` along a ray `(t u, t v)`. -/
noncomputable def P_slice (u v : ℝ) : Polynomial ℝ :=
  C p00 +
  C (p10 * u + p01 * v) * X +
  C (p20 * u ^ 2 + p11 * u * v + p02 * v ^ 2) * X ^ 2 +
  C (p30 * u ^ 3 + p21 * u ^ 2 * v + p12 * u * v ^ 2 + p03 * v ^ 3) * X ^ 3

/-- Homogeneous slice of `Q` along a ray `(t u, t v)`. -/
noncomputable def Q_slice (u v : ℝ) : Polynomial ℝ :=
  C q00 +
  C (q10 * u + q01 * v) * X +
  C (q20 * u ^ 2 + q11 * u * v + q02 * v ^ 2) * X ^ 2 +
  C (q30 * u ^ 3 + q21 * u ^ 2 * v + q12 * u * v ^ 2 + q03 * v ^ 3) * X ^ 3

/-- Exact total degree 3 for both `P` and `Q`. -/
theorem crn10_exact_degree_3 :
    (∀ u v t : ℝ, (P_slice u v).eval t = P (t * u) (t * v)) ∧
    (∀ u v t : ℝ, (Q_slice u v).eval t = Q (t * u) (t * v)) ∧
    (∀ u v : ℝ, (P_slice u v).natDegree ≤ 3) ∧
    (∀ u v : ℝ, (Q_slice u v).natDegree ≤ 3) ∧
    (P_slice 1 0).natDegree = 3 ∧
    (Q_slice 0 1).natDegree = 3 := by
  have hP_le : ∀ u v : ℝ, (P_slice u v).natDegree ≤ 3 := by
    intro u v
    unfold P_slice
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
        · simp
        · exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X]; decide)
      · exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; decide)
    · exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow])
  have hQ_le : ∀ u v : ℝ, (Q_slice u v).natDegree ≤ 3 := by
    intro u v
    unfold Q_slice
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
        · simp
        · exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X]; decide)
      · exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; decide)
    · exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow])
  refine ⟨?_, ?_, hP_le, hQ_le, ?_, ?_⟩
  · intro u v t
    unfold P_slice P
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  · intro u v t
    unfold Q_slice Q
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  · refine le_antisymm (hP_le 1 0) (le_natDegree_of_ne_zero ?_)
    have hcoeff : (P_slice 1 0).coeff 3 = p30 := by
      unfold P_slice
      simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
      norm_num
    rw [hcoeff]
    unfold p30
    norm_num
  · refine le_antisymm (hQ_le 0 1) (le_natDegree_of_ne_zero ?_)
    have hcoeff : (Q_slice 0 1).coeff 3 = q03 := by
      unfold Q_slice
      simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
      norm_num
    rw [hcoeff]
    unfold q03
    norm_num

/-- Exact equilibria at both positive-orthant foci `F1 = (103/64, 245/128)` and `F2 = (271/128, 39/32)`. -/
theorem crn10_equilibria :
    ((0 : ℝ) < (103 : ℝ) / 64 ∧ (0 : ℝ) < (245 : ℝ) / 128 ∧
      P ((103 : ℝ) / 64) ((245 : ℝ) / 128) = 0 ∧ Q ((103 : ℝ) / 64) ((245 : ℝ) / 128) = 0) ∧
    ((0 : ℝ) < (271 : ℝ) / 128 ∧ (0 : ℝ) < (39 : ℝ) / 32 ∧
      P ((271 : ℝ) / 128) ((39 : ℝ) / 32) = 0 ∧ Q ((271 : ℝ) / 128) ((39 : ℝ) / 32) = 0) := by
  unfold P Q p00 p10 p01 p20 p11 p02 p30 p21 p12 p03 q00 q10 q01 q20 q11 q02 q30 q21 q12 q03
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Analytic partial derivatives of `P` and `Q`. -/
noncomputable def Px (x y : ℝ) : ℝ :=
  p10 + 2 * p20 * x + p11 * y + 3 * p30 * x ^ 2 + 2 * p21 * x * y + p12 * y ^ 2

noncomputable def Py (x y : ℝ) : ℝ :=
  p01 + p11 * x + 2 * p02 * y + p21 * x ^ 2 + 2 * p12 * x * y + 3 * p03 * y ^ 2

noncomputable def Qx (x y : ℝ) : ℝ :=
  q10 + 2 * q20 * x + q11 * y + 3 * q30 * x ^ 2 + 2 * q21 * x * y + q12 * y ^ 2

noncomputable def Qy (x y : ℝ) : ℝ :=
  q01 + q11 * x + 2 * q02 * y + q21 * x ^ 2 + 2 * q12 * x * y + 3 * q03 * y ^ 2

theorem crn10_hasDerivAt (x y : ℝ) :
    HasDerivAt (fun t => P t y) (Px x y) x ∧
    HasDerivAt (fun t => P x t) (Py x y) y ∧
    HasDerivAt (fun t => Q t y) (Qx x y) x ∧
    HasDerivAt (fun t => Q x t) (Qy x y) y := by
  have h1 := hasDerivAt_id x
  have h2 := hasDerivAt_pow 2 x
  have h3 := hasDerivAt_pow 3 x
  have k1 := hasDerivAt_id y
  have k2 := hasDerivAt_pow 2 y
  have k3 := hasDerivAt_pow 3 y
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd := (((hasDerivAt_const x (p00 + p01 * y + p02 * y ^ 2 + p03 * y ^ 3)).add
        (h1.const_mul (p10 + p11 * y + p12 * y ^ 2))).add
        (h2.const_mul (p20 + p21 * y))).add (h3.const_mul p30)
    have hval : 0 + (p10 + p11 * y + p12 * y ^ 2) * 1 +
        (p20 + p21 * y) * (↑(2 : ℕ) * x ^ (2 - 1)) + p30 * (↑(3 : ℕ) * x ^ (3 - 1)) = Px x y := by
      unfold Px; push_cast; norm_num; ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      unfold P; simp only [Pi.add_apply, id_eq]; ring)
  · have hd := (((hasDerivAt_const y (p00 + p10 * x + p20 * x ^ 2 + p30 * x ^ 3)).add
        (k1.const_mul (p01 + p11 * x + p21 * x ^ 2))).add
        (k2.const_mul (p02 + p12 * x))).add (k3.const_mul p03)
    have hval : 0 + (p01 + p11 * x + p21 * x ^ 2) * 1 +
        (p02 + p12 * x) * (↑(2 : ℕ) * y ^ (2 - 1)) + p03 * (↑(3 : ℕ) * y ^ (3 - 1)) = Py x y := by
      unfold Py; push_cast; norm_num; ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      unfold P; simp only [Pi.add_apply, id_eq]; ring)
  · have hd := (((hasDerivAt_const x (q00 + q01 * y + q02 * y ^ 2 + q03 * y ^ 3)).add
        (h1.const_mul (q10 + q11 * y + q12 * y ^ 2))).add
        (h2.const_mul (q20 + q21 * y))).add (h3.const_mul q30)
    have hval : 0 + (q10 + q11 * y + q12 * y ^ 2) * 1 +
        (q20 + q21 * y) * (↑(2 : ℕ) * x ^ (2 - 1)) + q30 * (↑(3 : ℕ) * x ^ (3 - 1)) = Qx x y := by
      unfold Qx; push_cast; norm_num; ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      unfold Q; simp only [Pi.add_apply, id_eq]; ring)
  · have hd := (((hasDerivAt_const y (q00 + q10 * x + q20 * x ^ 2 + q30 * x ^ 3)).add
        (k1.const_mul (q01 + q11 * x + q21 * x ^ 2))).add
        (k2.const_mul (q02 + q12 * x))).add (k3.const_mul q03)
    have hval : 0 + (q01 + q11 * x + q21 * x ^ 2) * 1 +
        (q02 + q12 * x) * (↑(2 : ℕ) * y ^ (2 - 1)) + q03 * (↑(3 : ℕ) * y ^ (3 - 1)) = Qy x y := by
      unfold Qy; push_cast; norm_num; ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      unfold Q; simp only [Pi.add_apply, id_eq]; ring)

/-- Exact Jacobian at `F1 = (103/64, 245/128)` has strictly negative trace, strictly positive
determinant, and strictly negative discriminant (attracting focus surrounded by 6 nested
alternating cycles `F1_1 (U) ⊂ F1_2 (S) ⊂ F1_3 (U) ⊂ F1_4 (S) ⊂ F1_5 (U) ⊂ F1_6 (S)`). -/
theorem crn10_focus1_attracting :
    let x1 : ℝ := (103 : ℝ) / 64
    let y1 : ℝ := (245 : ℝ) / 128
    let tr1 := Px x1 y1 + Qy x1 y1
    let det1 := Px x1 y1 * Qy x1 y1 - Py x1 y1 * Qx x1 y1
    tr1 < 0 ∧ det1 > 0 ∧ tr1 ^ 2 - 4 * det1 < 0 := by
  dsimp only
  unfold Px Py Qx Qy p10 p01 p20 p11 p02 p30 p21 p12 p03 q10 q01 q20 q11 q02 q30 q21 q12 q03
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Exact Jacobian at `F2 = (271/128, 39/32)` has strictly positive trace, strictly positive
determinant, and strictly negative discriminant (repelling focus surrounded by 4 nested
alternating cycles `F2_1 (S) ⊂ F2_2 (U) ⊂ F2_3 (S) ⊂ F2_4 (U)`). -/
theorem crn10_focus2_repelling :
    let x2 : ℝ := (271 : ℝ) / 128
    let y2 : ℝ := (39 : ℝ) / 32
    let tr2 := Px x2 y2 + Qy x2 y2
    let det2 := Px x2 y2 * Qy x2 y2 - Py x2 y2 * Qx x2 y2
    tr2 > 0 ∧ det2 > 0 ∧ tr2 ^ 2 - 4 * det2 < 0 := by
  dsimp only
  unfold Px Py Qx Qy p10 p01 p20 p11 p02 p30 p21 p12 p03 q10 q01 q20 q11 q02 q30 q21 q12 q03
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end ReversibleCubicCrn
