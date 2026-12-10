import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# General-Dimension Pure-Kernel Krawczyk–Banach Contraction & Uniqueness Theorem

This module formalizes the exact finite-dimensional `ℓ_∞` Krawczyk–Banach fixed-point,
uniqueness, and Jacobian nonsingularity theorem underlying our standalone multi-shooting
limit-cycle verifier (`python/verify_crn_cycles.py and julia/`):

Given a differentiable multi-shooting map `F : (Fin d → ℝ) → (Fin d → ℝ)` with partial
derivative matrix `DF`, center `u0`, box radius `δ > 0`, preconditioner `R`, contraction
constant `q ∈ [0, 1)`, and entrywise bound matrix `M` on `I - R * DF(w)` over
`closedBox u0 δ`:
- if `‖R · F(u0)‖_∞ + q * δ ≤ δ`, and
- `∑_j M_{i,j} ≤ q` for every row `i`,

then there exists a **unique** zero `u* ∈ closedBox u0 δ` of `F`, and both `R` and
`DF(u*)` are nonsingular (`det ≠ 0`).

Strictly pure-kernel (`[propext, Classical.choice, Quot.sound]`), zero `sorry`/`native_decide`.
-/

namespace ReversibleCubicCrn

open Set Matrix Finset

/-- Closed `ℓ_∞` box in `Fin d → ℝ` centered at `u0` of radius `δ`. -/
def closedBox {d : ℕ} (u0 : Fin d → ℝ) (δ : ℝ) : Set (Fin d → ℝ) :=
  {u | ∀ r : Fin d, |u r - u0 r| ≤ δ}

lemma closedBox_isClosed {d : ℕ} (u0 : Fin d → ℝ) (δ : ℝ) :
    IsClosed (closedBox u0 δ) := by
  have heq : closedBox u0 δ = ⋂ r : Fin d, {u : Fin d → ℝ | |u r - u0 r| ≤ δ} := by
    ext u; simp [closedBox]
  rw [heq]
  exact isClosed_iInter (fun r =>
    isClosed_le ((continuous_apply r).sub continuous_const).abs continuous_const)

lemma mem_closedBox_center {d : ℕ} (u0 : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    u0 ∈ closedBox u0 δ := by
  intro r; simp [hδ]

lemma dist_le_of_coord {d : ℕ} (u v : Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ r : Fin d, |u r - v r| ≤ M) :
    dist u v ≤ M := by
  rw [dist_pi_le_iff hM]
  intro r
  simpa [Real.dist_eq] using h r

lemma coord_abs_le_dist {d : ℕ} (u v : Fin d → ℝ) (r : Fin d) :
    |u r - v r| ≤ dist u v := by
  simpa [Real.dist_eq] using dist_le_pi_dist u v r

/-- 1D MVT along a single coordinate inside `[c0 - δ, c0 + δ]`. -/
lemma mvt_1d_box {g g' : ℝ → ℝ} {a b c0 δ M : ℝ}
    (ha : |a - c0| ≤ δ) (hb : |b - c0| ≤ δ)
    (hderiv : ∀ t, |t - c0| ≤ δ → HasDerivAt g (g' t) t)
    (hbound : ∀ t, |t - c0| ≤ δ → |g' t| ≤ M) :
    |g b - g a| ≤ M * |b - a| := by
  have hconv : Convex ℝ {t : ℝ | |t - c0| ≤ δ} := by
    have heq : {t : ℝ | |t - c0| ≤ δ} = Set.Icc (c0 - δ) (c0 + δ) := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
      constructor <;> intro h <;> constructor <;> linarith
    rw [heq]
    exact convex_Icc _ _
  have hsub : ∀ t ∈ {t : ℝ | |t - c0| ≤ δ},
      HasDerivWithinAt g (g' t) {t : ℝ | |t - c0| ≤ δ} t :=
    fun t ht => (hderiv t ht).hasDerivWithinAt
  have hnorm : ∀ t ∈ {t : ℝ | |t - c0| ≤ δ}, ‖g' t‖ ≤ M := fun t ht => by
    simpa [Real.norm_eq_abs] using hbound t ht
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hsub hnorm ha hb
  simpa [Real.norm_eq_abs] using h

/-- Coordinate-by-coordinate MVT on `closedBox u0 δ`. -/
lemma lipschitz_on_box {d : ℕ} {u0 : Fin d → ℝ} {δ : ℝ}
    (g : (Fin d → ℝ) → ℝ) {dg : Fin d → (Fin d → ℝ) → ℝ} {M : Fin d → ℝ}
    (hderiv : ∀ w ∈ closedBox u0 δ, ∀ r : Fin d,
      HasDerivAt (fun t => g (Function.update w r t)) (dg r w) (w r))
    (hbound : ∀ w ∈ closedBox u0 δ, ∀ r : Fin d, |dg r w| ≤ M r)
    {u v : Fin d → ℝ} (hu : u ∈ closedBox u0 δ) (hv : v ∈ closedBox u0 δ) :
    |g v - g u| ≤ (∑ r : Fin d, M r) * dist v u := by
  let w : ℕ → (Fin d → ℝ) := fun j r => if r.val < j then v r else u r
  have hw_mem : ∀ j, w j ∈ closedBox u0 δ := by
    intro j r
    dsimp only [w]
    split_ifs
    · exact hv r
    · exact hu r
  have hw_step : ∀ j (hj : j < d),
      |g (w (j + 1)) - g (w j)| ≤ M ⟨j, hj⟩ * dist v u := by
    intro j hj
    let r : Fin d := ⟨j, hj⟩
    have hupd : w (j + 1) = Function.update (w j) r (v r) := by
      ext s
      dsimp only [w, r]
      by_cases hsr : s = ⟨j, hj⟩
      · subst hsr; simp
      · have hne : s.val ≠ j := fun h => hsr (Fin.ext h)
        rw [Function.update_of_ne hsr]
        by_cases hlt : s.val < j
        · have hlt' : s.val < j + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ s.val < j + 1 := by omega
          simp [hlt, hlt']
    have hwjr : w j r = u r := by simp [w, r]
    have h1d : ∀ t, |t - u0 r| ≤ δ →
        HasDerivAt (fun s => g (Function.update (w j) r s))
          (dg r (Function.update (w j) r t)) t := by
      intro t ht
      have hw'_mem : Function.update (w j) r t ∈ closedBox u0 δ := by
        intro s
        by_cases hsr : s = r
        · subst hsr; simpa [Function.update_self] using ht
        · rw [Function.update_of_ne hsr]; exact hw_mem j s
      have hd := hderiv (Function.update (w j) r t) hw'_mem r
      simpa [Function.update_idem, Function.update_self] using hd
    have h1d_b : ∀ t, |t - u0 r| ≤ δ → |dg r (Function.update (w j) r t)| ≤ M r := by
      intro t ht
      have hw'_mem : Function.update (w j) r t ∈ closedBox u0 δ := by
        intro s
        by_cases hsr : s = r
        · subst hsr; simpa [Function.update_self] using ht
        · rw [Function.update_of_ne hsr]; exact hw_mem j s
      exact hbound _ hw'_mem r
    have hmvt := mvt_1d_box (hu r) (hv r) h1d h1d_b
    have hupd_u : Function.update (w j) r (u r) = w j := by
      rw [← hwjr]; exact Function.update_eq_self r (w j)
    have hstep_eq : g (w (j + 1)) - g (w j) =
        g (Function.update (w j) r (v r)) - g (Function.update (w j) r (u r)) := by
      rw [hupd, hupd_u]
    rw [hstep_eq]
    have hMr_nn : 0 ≤ M r := le_trans (abs_nonneg _) (h1d_b (u r) (hu r))
    calc |g (Function.update (w j) r (v r)) - g (Function.update (w j) r (u r))|
        ≤ M r * |v r - u r| := hmvt
      _ ≤ M r * dist v u := mul_le_mul_of_nonneg_left (coord_abs_le_dist v u r) hMr_nn
  have htel : ∀ n (hn : n ≤ d),
      |g (w n) - g (w 0)| ≤
        (∑ r ∈ Finset.univ.filter (fun r : Fin d => r.val < n), M r) * dist v u := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hlt : n < d := by omega
      have htri : |g (w (n + 1)) - g (w 0)| ≤
          |g (w (n + 1)) - g (w n)| + |g (w n) - g (w 0)| := by
        have : g (w (n + 1)) - g (w 0) =
            (g (w (n + 1)) - g (w n)) + (g (w n) - g (w 0)) := by ring
        rw [this]; exact abs_add_le _ _
      have hset : Finset.univ.filter (fun r : Fin d => r.val < n + 1) =
          insert ⟨n, hlt⟩ (Finset.univ.filter (fun r : Fin d => r.val < n)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hnotmem : (⟨n, hlt⟩ : Fin d) ∉ Finset.univ.filter (fun r : Fin d => r.val < n) := by
        simp
      rw [hset, Finset.sum_insert hnotmem, add_mul]
      exact le_trans htri (add_le_add (hw_step n hlt) (ih (by omega)))
  have hwk : w d = v := by ext r; simp [w, r.isLt]
  have hw0 : w 0 = u := by ext r; simp [w]
  have hfilt : Finset.univ.filter (fun r : Fin d => r.val < d) = Finset.univ := by ext r; simp
  have hres := htel d (le_refl d)
  rw [hwk, hw0, hfilt] at hres
  exact hres

/-! ### 2. Nonsingularity and `d`-Dimensional Krawczyk–Banach Theorem -/

/-- A square real matrix with trivial kernel has nonzero determinant. -/
lemma det_ne_zero_of_mulVec_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι ℝ) (hker : ∀ z : ι → ℝ, J.mulVec z = 0 → z = 0) :
    J.det ≠ 0 := by
  have hinj : Function.Injective (Matrix.toLin' J) := by
    intro x y hxy
    have hsub : J.mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (hker (x - y) hsub)
  have hbij : Function.Bijective (Matrix.toLin' J) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.ofBijective (Matrix.toLin' J) hbij
  let K : Matrix ι ι ℝ := LinearMap.toMatrix' (e.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
  have hKJ : K * J = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    change (K * J).mulVec v = (1 : Matrix ι ι ℝ).mulVec v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hK : K.mulVec (J.mulVec v) = e.symm (e v) := by
      change Matrix.toLin' K (Matrix.toLin' J v) = e.symm (e v)
      simp [K, e]
    rw [hK, e.symm_apply_apply]
  have hdet : K.det * J.det = 1 := by
    rw [← Matrix.det_mul, hKJ, Matrix.det_one]
  intro hJ
  rw [hJ, mul_zero] at hdet
  norm_num at hdet

/-- If `‖I - R * J‖_∞ ≤ q < 1`, then both `R` and `J` are nonsingular (`det ≠ 0`). -/
lemma det_ne_zero_of_infNorm_sub_le {d : ℕ} (R J : Matrix (Fin d) (Fin d) ℝ)
    {q : ℝ} (hq : q < 1)
    (hdom : ∀ p : Fin d, ∑ s : Fin d, |(1 - R * J) p s| ≤ q) :
    Matrix.det R ≠ 0 ∧ Matrix.det J ≠ 0 := by
  have hRJ_det : Matrix.det (R * J) ≠ 0 := by
    apply det_ne_zero_of_mulVec_injective (R * J)
    intro v hv
    by_contra hne
    have hpos : 0 < dist v 0 := dist_pos.mpr hne
    have hq_nn : 0 ≤ q := by
      rcases isEmpty_or_nonempty (Fin d) with hempty | ⟨⟨p0⟩⟩
      · exact False.elim (hne (Subsingleton.elim v 0))
      · exact le_trans (Finset.sum_nonneg fun s _ => abs_nonneg _) (hdom p0)
    have hcoord : ∀ p : Fin d, |v p| ≤ q * dist v 0 := by
      intro p
      have heq : v p = ((1 - R * J).mulVec v) p := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_zero]
      rw [heq]
      dsimp only [Matrix.mulVec, dotProduct]
      calc |∑ s : Fin d, (1 - R * J) p s * v s|
          ≤ ∑ s : Fin d, |(1 - R * J) p s * v s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s : Fin d, |(1 - R * J) p s| * dist v 0 := by
            apply Finset.sum_le_sum
            intro s _
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.dist_eq] using coord_abs_le_dist v 0 s) (abs_nonneg _)
        _ = (∑ s : Fin d, |(1 - R * J) p s|) * dist v 0 := (Finset.sum_mul ..).symm
        _ ≤ q * dist v 0 := mul_le_mul_of_nonneg_right (hdom p) (le_of_lt hpos)
    have hdist : dist v 0 ≤ q * dist v 0 := by
      apply dist_le_of_coord v 0 (mul_nonneg hq_nn (le_of_lt hpos))
      intro p; simpa using hcoord p
    nlinarith
  rw [Matrix.det_mul] at hRJ_det
  exact mul_ne_zero_iff.mp hRJ_det

/-- If `det R ≠ 0` and `R *ᵥ v = 0`, then `v = 0`. -/
lemma eq_zero_of_mulVec_eq_zero {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (hR : Matrix.det R ≠ 0) {v : Fin d → ℝ} (hv : R.mulVec v = 0) : v = 0 := by
  have hinv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hR)
  calc v = (1 : Matrix (Fin d) (Fin d) ℝ).mulVec v := (Matrix.one_mulVec v).symm
    _ = (R⁻¹ * R).mulVec v := by rw [hinv]
    _ = R⁻¹.mulVec (R.mulVec v) := (Matrix.mulVec_mulVec v R⁻¹ R).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

/-- **General `d`-Dimensional Krawczyk–Banach Existence, Uniqueness & Regularity Theorem.**
If `0 ≤ q < 1`, `δ > 0`, `‖R · F(u0)‖_∞ + q * δ ≤ δ`, and `‖I - R * DF(w)‖_∞ ≤ q`
on `closedBox u0 δ`, then there exists a **unique** `u* ∈ closedBox u0 δ` with `F u* = 0`,
and `(DF u*).det ≠ 0`. -/
theorem krawczyk_exists_unique_regular_zero {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (DF : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u0 : Fin d → ℝ) (δ q : ℝ) (hδ : 0 < δ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (R : Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ)
    (hderiv : ∀ w ∈ closedBox u0 δ, ∀ i j : Fin d,
      HasDerivAt (fun t => F (Function.update w j t) i) (DF w i j) (w j))
    (hself : ∀ i : Fin d, |(R.mulVec (F u0)) i| + q * δ ≤ δ)
    (hM : ∀ w ∈ closedBox u0 δ, ∀ i j : Fin d, |(1 - R * DF w) i j| ≤ M i j)
    (hrow : ∀ i : Fin d, ∑ j : Fin d, M i j ≤ q) :
    ∃ u ∈ closedBox u0 δ,
      F u = 0 ∧ (DF u).det ≠ 0 ∧ (∀ v ∈ closedBox u0 δ, F v = 0 → v = u) := by
  let K : (Fin d → ℝ) → (Fin d → ℝ) := fun u i => u i - (R.mulVec (F u)) i
  have hK_deriv : ∀ w ∈ closedBox u0 δ, ∀ i j : Fin d,
      HasDerivAt (fun t => K (Function.update w j t) i) ((1 - R * DF w) i j) (w j) := by
    intro w hw i j
    have hd_coord : HasDerivAt (fun t => Function.update w j t i)
        (if i = j then (1 : ℝ) else 0) (w j) := by
      by_cases hij : i = j
      · subst hij; simpa [Function.update_self] using hasDerivAt_id' (w i)
      · simpa [hij, Function.update_of_ne hij] using hasDerivAt_const (w j) (w i)
    have hd_sum : HasDerivAt
        (fun t => ∑ s : Fin d, R i s * F (Function.update w j t) s)
        (∑ s : Fin d, R i s * DF w s j) (w j) := by
      apply HasDerivAt.fun_sum
      intro s _
      exact (hderiv w hw s j).const_mul (R i s)
    have hsub := hd_coord.sub hd_sum
    change HasDerivAt (fun t => Function.update w j t i -
        ∑ s : Fin d, R i s * F (Function.update w j t) s) _ (w j)
    convert hsub using 1
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
  have hK_lip : ∀ u ∈ closedBox u0 δ, ∀ v ∈ closedBox u0 δ,
      dist (K v) (K u) ≤ q * dist v u := by
    intro u hu v hv
    apply dist_le_of_coord (K v) (K u) (mul_nonneg hq0 dist_nonneg)
    intro i
    have hlip_i := lipschitz_on_box (fun z => K z i)
      (fun w hw j => hK_deriv w hw i j) (fun w hw j => hM w hw i j) hu hv
    exact le_trans hlip_i (mul_le_mul_of_nonneg_right (hrow i) dist_nonneg)
  have hK_maps : ∀ u ∈ closedBox u0 δ, K u ∈ closedBox u0 δ := by
    intro u hu i
    have hstep1 : |K u i - K u0 i| ≤ q * δ := by
      have h1 := coord_abs_le_dist (K u) (K u0) i
      have h2 := hK_lip u0 (mem_closedBox_center u0 (le_of_lt hδ)) u hu
      have h3 : dist u u0 ≤ δ := dist_le_of_coord u u0 (le_of_lt hδ) hu
      have h4 : q * dist u u0 ≤ q * δ := mul_le_mul_of_nonneg_left h3 hq0
      linarith
    have hstep2 : |K u0 i - u0 i| = |(R.mulVec (F u0)) i| := by
      have : K u0 i - u0 i = -(R.mulVec (F u0) i) := by dsimp only [K]; ring
      rw [this, abs_neg]
    have htri : |K u i - u0 i| ≤ |K u i - K u0 i| + |K u0 i - u0 i| := by
      have : K u i - u0 i = (K u i - K u0 i) + (K u0 i - u0 i) := by ring
      rw [this]; exact abs_add_le _ _
    have hself_i := hself i
    linarith
  have : CompleteSpace (closedBox u0 δ) := (closedBox_isClosed u0 δ).completeSpace_coe
  let Ksub : closedBox u0 δ → closedBox u0 δ := fun u => ⟨K u.1, hK_maps u.1 u.2⟩
  let qK : NNReal := ⟨q, hq0⟩
  have hqK : qK < 1 := by exact_mod_cast hq1
  have hK_contr : ContractingWith qK Ksub := by
    refine ⟨hqK, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro v u
    exact hK_lip u.1 u.2 v.1 v.2
  let u0sub : closedBox u0 δ := ⟨u0, mem_closedBox_center u0 (le_of_lt hδ)⟩
  obtain ⟨uStar, hfixed, _, _⟩ := hK_contr.exists_fixedPoint u0sub (by simp)
  have hdomStar : ∀ i : Fin d, ∑ j : Fin d, |(1 - R * DF uStar.1) i j| ≤ q := by
    intro i
    exact le_trans (Finset.sum_le_sum fun j _ => hM uStar.1 uStar.2 i j) (hrow i)
  have hdet := det_ne_zero_of_infNorm_sub_le R (DF uStar.1) hq1 hdomStar
  have hF0 : F uStar.1 = 0 := by
    apply eq_zero_of_mulVec_eq_zero R hdet.1
    ext i
    have hi : uStar.1 i - R.mulVec (F uStar.1) i = uStar.1 i :=
      congrFun (congrArg Subtype.val hfixed) i
    rw [Pi.zero_apply]
    linarith
  have huniq : ∀ v ∈ closedBox u0 δ, F v = 0 → v = uStar.1 := by
    intro v hv hFv
    have hKv : K v = v := by
      ext i
      dsimp only [K]
      rw [hFv, Matrix.mulVec_zero, Pi.zero_apply, sub_zero]
    have hKu : K uStar.1 = uStar.1 := congrArg Subtype.val hfixed
    have hdist : dist v uStar.1 ≤ q * dist v uStar.1 := by
      have h := hK_lip uStar.1 uStar.2 v hv
      rw [hKv, hKu] at h
      exact h
    have hzero : dist v uStar.1 = 0 := by
      have hnn : 0 ≤ dist v uStar.1 := dist_nonneg
      nlinarith
    exact dist_eq_zero.mp hzero
  exact ⟨uStar.1, uStar.2, hF0, hdet.2, huniq⟩

end ReversibleCubicCrn
