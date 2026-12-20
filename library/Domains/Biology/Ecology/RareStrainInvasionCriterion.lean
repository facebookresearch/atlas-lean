/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.ConsumerResourceInvasion
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import MathlibExt.Analysis.ODE.LinearizedInstability

/-! # Stability at a boundary equilibrium of a finite consumer-resource system

At a vanishing abundance the corresponding row of the Jacobian is diagonal. To test
linearized instability relative to the admissible states, square the vanishing constrained
coordinates before applying the unrestricted instability theorem.

## References

* [E. Bakkeren et al., *Strain displacement in microbiomes via ecological competition*
  (Results, Eqs. (1)–(2); Supplementary Information, Theorem 1)][bakkeren2025displacement].
-/

namespace WantedExt.Biology.RareStrainInvasionWanted

open Filter Topology Set Matrix
open scoped Manifold
open Domains.Biology.Ecology.ConsumerResourceInvasion
open MathlibExt.Analysis.ODE

noncomputable section

variable {J : Type*}

section Matrices

variable [Fintype J] [DecidableEq J]

-- Use the coordinate matrix for the derivative so that individual rows can be read directly.
private abbrev jac (f : (J → ℝ) → J → ℝ) (p : J → ℝ) : Matrix J J ℝ :=
  LinearMap.toMatrix' (fderiv ℝ f p).toLinearMap

-- The matrix represents the actual Fréchet derivative at a smooth point.
private lemma jac_deriv {f : (J → ℝ) → J → ℝ} {p : J → ℝ} (hf : ContDiff ℝ 1 f) :
    HasFDerivAt f (LinearMap.toContinuousLinearMap (jac f p).toLin') p := by
  rw [jac, Matrix.toLin'_toMatrix']
  exact (hf.differentiable one_ne_zero p).hasFDerivAt

-- Its columns are the derivatives along individual coordinate directions.
private lemma jac_entry (f : (J → ℝ) → J → ℝ) (p : J → ℝ) (i j : J) :
    jac f p i j = (fderiv ℝ f p (Pi.single j 1)) i := by
  simp [jac, LinearMap.toMatrix'_apply]

-- A coordinate row that is scalar multiplication gives a spectral value, even with coupling
-- in the corresponding column: subtracting this scalar produces a matrix with a zero row.
private lemma mem_spectrum_of_row {A : Matrix J J ℝ} (i : J) (a : ℝ)
    (h : ∀ j, A i j = if i = j then a else 0) :
    (a : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  by_cases hij : i = j
  · subst j
    simp [Algebra.algebraMap_eq_smul_one, h]
  · simp [Algebra.algebraMap_eq_smul_one, hij, h]

end Matrices

-- Specialize the manifold definition to curves in a coordinate vector space.
set_option backward.isDefEq.respectTransparency false in
private lemma curve_iff {K : Type*} [Fintype K] {f : (K → ℝ) → K → ℝ}
    {x : ℝ → K → ℝ} {s : Set ℝ} :
    IsMIntegralCurveOn (I := 𝓘(ℝ, K → ℝ)) x f s ↔
      ∀ t ∈ s, HasDerivWithinAt x (f (x t)) s t := by
  constructor <;> intro h t ht
  · exact (h t ht).hasFDerivWithinAt
  · exact (h t ht).hasFDerivWithinAt.hasMFDerivWithinAt

-- Only zero constrained coordinates are squared; nonzero coordinates retain their units.
private def foldFace (Z : Set J) [DecidablePred (· ∈ Z)] (x : J → ℝ) (i : J) : ℝ :=
  if i ∈ Z then x i ^ 2 else x i

-- Squaring a fixed subset of coordinates is polynomial.
private lemma fold_smooth [Fintype J] (Z : Set J) [DecidablePred (· ∈ Z)] :
    ContDiff ℝ 1 (foldFace Z) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i ∈ Z <;> simp only [foldFace, hi, ↓reduceIte] <;> fun_prop

-- At the equilibrium the masked coordinates are already zero.
private lemma fold_fix {Z : Set J} [DecidablePred (· ∈ Z)] {p : J → ℝ}
    (hz : ∀ i ∈ Z, p i = 0) : foldFace Z p = p := by
  ext i
  by_cases hi : i ∈ Z
  · simp [foldFace, hi, hz i hi]
  · simp [foldFace, hi]

-- A smooth vector field on both signs whose solutions fold to solutions of the original field.
private def lifted (Z : Set J) [DecidablePred (· ∈ Z)] (f : (J → ℝ) → J → ℝ)
    (g : J → (J → ℝ) → ℝ) (x : J → ℝ) (i : J) : ℝ :=
  if i ∈ Z then x i * (g i (foldFace Z x) / 2) else f (foldFace Z x) i

variable [Fintype J]

-- No square root occurs in the lifted field, even at a zero coordinate.
private lemma lifted_smooth {Z : Set J} [DecidablePred (· ∈ Z)] {f : (J → ℝ) → J → ℝ}
    {g : J → (J → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ∀ i ∈ Z, ContDiff ℝ 1 (g i)) :
    ContDiff ℝ 1 (lifted Z f g) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i ∈ Z
  · simp only [lifted, hi, ↓reduceIte]
    exact (contDiff_apply ℝ (fun _ : J => ℝ) i).mul (((hg i hi).comp (fold_smooth Z)).div_const 2)
  · simp only [lifted, hi, ↓reduceIte]
    exact (contDiff_pi.mp hf i).comp (fold_smooth Z)

-- Differentiating the square cancels the factor of two in the lifted field.
omit [Fintype J] in
private lemma fold_solution {Z : Set J} [DecidablePred (· ∈ Z)] {f : (J → ℝ) → J → ℝ}
    {g : J → (J → ℝ) → ℝ} (hrow : ∀ i ∈ Z, ∀ x, f x i = x i * g i x)
    {x : ℝ → J → ℝ} {t : ℝ} (hx : HasDerivAt x (lifted Z f g (x t)) t) :
    HasDerivAt (fun s => foldFace Z (x s)) (f (foldFace Z (x t))) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hi := hasDerivAt_pi.mp hx i
  by_cases h : i ∈ Z
  · simp only [hrow i h, foldFace, h, ↓reduceIte]
    convert hi.pow 2 using 1
    simp [lifted, h]
    ring
  · simpa only [foldFace, lifted, h, ↓reduceIte] using hi

-- Near the fixed point, controlling the folded displacement controls both signs of a lift.
private lemma small_of_fold_small {Z : Set J} [DecidablePred (· ∈ Z)] {p x : J → ℝ}
    (hz : ∀ i ∈ Z, p i = 0) {ε : ℝ} (hε : 0 < ε)
    (hx : ‖foldFace Z x - p‖ < min ε (ε ^ 2)) : ‖x - p‖ < ε := by
  apply (pi_norm_lt_iff hε).mpr
  intro i
  have hi := (norm_le_pi_norm (foldFace Z x - p) i).trans_lt hx
  by_cases h : i ∈ Z
  · have hsq := hi.trans_le (min_le_right _ _)
    simp [foldFace, h, hz i h, Real.norm_eq_abs] at hsq ⊢
    nlinarith [sq_abs (x i), abs_nonneg (x i)]
  · simpa [foldFace, h] using hi.trans_le (min_le_left _ _)

variable [DecidableEq J]

-- A positive eigenvalue of the lift supplies a finite escaping segment, whose folded image
-- starts in the admissible set. This uses stability only on that set, not on the ambient space.
private lemma lifted_spectral_bound {Z : Set J} [DecidablePred (· ∈ Z)]
    {A : Set (J → ℝ)} {f : (J → ℝ) → J → ℝ} {g : J → (J → ℝ) → ℝ} {p : J → ℝ}
    (hz : ∀ i ∈ Z, p i = 0) (he : f p = 0) (hf : ContDiff ℝ 1 f)
    (hg : ∀ i ∈ Z, ContDiff ℝ 1 (g i)) (hrow : ∀ i ∈ Z, ∀ x, f x i = x i * g i x)
    (hA : ∀ᶠ x in 𝓝 p, foldFace Z x ∈ A) (hs : IsLyapunovStableOn f A p)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((jac (lifted Z f g) p).map (algebraMap ℝ ℂ))) : μ.re ≤ 0 := by
  by_contra! hpos
  have hfix := fold_fix hz
  have hle : lifted Z f g p = 0 := by
    ext i
    by_cases hi : i ∈ Z
    · simp [lifted, hi, hz i hi]
    · simp [lifted, hi, hfix, he]
  have hC := lifted_smooth hf hg
  obtain ⟨ε, hε, esc⟩ := LinearizedInstability.exists_unstable_of_hasFDerivAt hle hC
    (jac_deriv hC) ⟨μ, hμ, hpos⟩
  obtain ⟨η, hη, stab⟩ := hs (min ε (ε ^ 2)) (lt_min hε (sq_pos_of_pos hε))
  have hnear : ∀ᶠ x in 𝓝 p, foldFace Z x ∈ Metric.ball p η := by
    have hcont := (fold_smooth Z).continuous.continuousAt (x := p)
    rw [ContinuousAt, hfix] at hcont
    exact hcont (Metric.ball_mem_nhds p hη)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hA.and hnear)
  obtain ⟨y, hy, T, hT, x, h₀, dx, far⟩ := esc (min ε δ) (lt_min hε hδ)
  rcases hT.eq_or_lt with h | h
  · subst T
    rw [h₀] at far
    exact far.not_gt (hy.trans_le (min_le_left _ _))
  have hb := hball y (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hy.trans_le (min_le_right _ _))
  have hc := curve_iff.mpr (fun t ht => (fold_solution hrow (dx t ht)).hasDerivWithinAt)
  have hsmall := stab T h (fun s => foldFace Z (x s)) hc (h₀ ▸ hb.1) (by
    rw [h₀, ← dist_eq_norm]; exact hb.2) T ⟨h.le, le_rfl⟩
  exact far.not_gt (small_of_fold_small hz hε hsmall)

-- Read a Jacobian entry as the velocity along the corresponding coordinate line.
private lemma along_coord {f : (J → ℝ) → J → ℝ} (hf : ContDiff ℝ 1 f) (p : J → ℝ) (i j : J) :
    HasDerivAt (fun t : ℝ => f (p + t • Pi.single j 1) i) (jac f p i j) 0 := by
  let e : J → ℝ := Pi.single j 1
  let L := fun t : ℝ => p + t • e
  have hl : HasDerivAt L e 0 := by
    simpa [L] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add p
  have hd := (hf.differentiable one_ne_zero (L 0)).hasFDerivAt.comp_hasDerivAt 0 hl
  simpa [jac_entry, L, e] using hasDerivAt_pi.mp hd i

-- Where the coordinate vanishes, the product rule leaves only its diagonal coefficient.
private lemma factor_row {f : (J → ℝ) → J → ℝ} (hf : ContDiff ℝ 1 f) {g : (J → ℝ) → ℝ}
    (hg : ContDiff ℝ 1 g) {p : J → ℝ} {i : J} (hi : p i = 0) (heq : ∀ x, f x i = x i * g x)
    (j : J) : jac f p i j = if i = j then g p else 0 := by
  let e : J → ℝ := Pi.single j 1
  let L := fun t : ℝ => p + t • e
  have hl : HasDerivAt L e 0 := by
    simpa [L] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add p
  have hg' := (hg.differentiable one_ne_zero (L 0)).hasFDerivAt.comp_hasDerivAt 0 hl
  have hd := (hasDerivAt_pi.mp hl i).mul hg'
  have ha : HasDerivAt (fun t => (L t) i * g (L t)) (jac f p i j) 0 := by
    simpa only [heq, L, e] using along_coord hf p i j
  have h := ha.unique hd
  by_cases hij : i = j
  · subst j
    simpa [e, L, hi] using h
  · simpa [e, L, hij, Ne.symm hij, hi] using h

-- On the remaining rows the coordinate lines tangent to the face are unchanged by folding.
private lemma unmasked_entry {Z : Set J} [DecidablePred (· ∈ Z)] {f : (J → ℝ) → J → ℝ}
    {g : J → (J → ℝ) → ℝ} {p : J → ℝ} (hz : ∀ k ∈ Z, p k = 0) (hf : ContDiff ℝ 1 f)
    (hg : ∀ k ∈ Z, ContDiff ℝ 1 (g k)) {i j : J} (hi : i ∉ Z) (hj : j ∉ Z) :
    jac (lifted Z f g) p i j = jac f p i j := by
  have hline (t : ℝ) : foldFace Z (p + t • Pi.single j 1) = p + t • Pi.single j 1 := by
    ext k
    by_cases hk : k ∈ Z
    · have hkj : k ≠ j := fun h => hj (h ▸ hk)
      simp [foldFace, hk, hz k hk, hkj.symm]
    · simp [foldFace, hk]
  apply HasDerivAt.unique _ (along_coord hf p i j)
  simpa only [lifted, hi, ↓reduceIte, hline] using along_coord (lifted_smooth hf hg) p i j

-- Use eigenvectors also for the empty index type: then the nonzero-vector clause is impossible.
private lemma spectrum_vec {A : Matrix J J ℂ} {μ : ℂ} :
    μ ∈ spectrum ℂ A ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩
  · rintro ⟨v, hv, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩

-- Multiplying by an isolated row reads just that entry of the vector.
private lemma mulVec_row {A : Matrix J J ℝ} {i : J} {a : ℝ} (v : J → ℂ)
    (ha : ∀ j, A i j = if i = j then a else 0) :
    ((A.map (algebraMap ℝ ℂ)) *ᵥ v) i = (a : ℂ) * v i := by
  classical
  simp [Matrix.mulVec, dotProduct, ha, apply_ite, ite_mul]

-- If a growing eigenvector uses a masked coordinate, its eigenvalue is the diagonal entry
-- there, which survives with half its value in the lift. Otherwise the eigenvector itself lifts.
private lemma spectral_bound {Z : Set J} [DecidablePred (· ∈ Z)]
    {A : Set (J → ℝ)} {f : (J → ℝ) → J → ℝ} {g : J → (J → ℝ) → ℝ} {p : J → ℝ}
    (hz : ∀ i ∈ Z, p i = 0) (he : f p = 0) (hf : ContDiff ℝ 1 f)
    (hg : ∀ i ∈ Z, ContDiff ℝ 1 (g i)) (hrow : ∀ i ∈ Z, ∀ x, f x i = x i * g i x)
    (hA : ∀ᶠ x in 𝓝 p, foldFace Z x ∈ A) (hs : IsLyapunovStableOn f A p)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((jac f p).map (algebraMap ℝ ℂ))) : μ.re ≤ 0 := by
  let H := lifted Z f g
  have hC : ContDiff ℝ 1 H := lifted_smooth hf hg
  have rowH (i : J) (hi : i ∈ Z) (j : J) :
      jac H p i j = if i = j then g i p / 2 else 0 := by
    have hl := factor_row hC (((hg i hi).comp (fold_smooth Z)).div_const 2)
      (hz i hi) (fun x => by simp [H, lifted, hi]) j
    simpa [fold_fix hz] using hl
  have bound := fun {z : ℂ} (h : z ∈ spectrum ℂ ((jac H p).map (algebraMap ℝ ℂ))) =>
    lifted_spectral_bound hz he hf hg hrow hA hs h
  obtain ⟨v, hv, ev⟩ := spectrum_vec.mp hμ
  by_cases hzero : ∀ i ∈ Z, v i = 0
  · apply bound
    apply spectrum_vec.mpr
    refine ⟨v, hv, ?_⟩
    ext i
    by_cases hi : i ∈ Z
    · rw [mulVec_row v (rowH i hi)]
      simp [hzero i hi]
    · rw [← ev]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ Z
      · simp [hzero j hj]
      · simp [H, unmasked_entry hz hf hg hi hj]
  · push Not at hzero
    obtain ⟨i, hi, hvi⟩ := hzero
    have hm := congrFun ev i
    rw [mulVec_row v (factor_row hf (hg i hi) (hz i hi) (hrow i hi))] at hm
    change (g i p : ℂ) * v i = μ * v i at hm
    rw [← mul_right_cancel₀ hvi hm]
    have hhalf := bound (mem_spectrum_of_row i _ (rowH i hi))
    simp only [Complex.ofReal_re] at hhalf ⊢
    linarith

-- For mixed coordinates the only masked directions are the binding inequalities. The other
-- constrained coordinates stay positive in an ordinary open neighborhood of the equilibrium.
private lemma orthant_bound {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {f : ((I ⊕ K) → ℝ) → (I ⊕ K) → ℝ} {p : (I ⊕ K) → ℝ} (g : I → ((I ⊕ K) → ℝ) → ℝ)
    (hp : ∀ i, 0 ≤ p (.inl i)) (he : f p = 0) (hf : ContDiff ℝ 1 f)
    (hg : ∀ i, ContDiff ℝ 1 (g i)) (hrow : ∀ i x, f x (.inl i) = x (.inl i) * g i x)
    (hs : IsLyapunovStableOn f {x | ∀ i, 0 ≤ x (.inl i)} p)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((jac f p).map (algebraMap ℝ ℂ))) : μ.re ≤ 0 := by
  classical
  let Z : Set (I ⊕ K) := {k | k.elim (fun i => p (.inl i) = 0) (fun _ => False)}
  let G : (I ⊕ K) → ((I ⊕ K) → ℝ) → ℝ := Sum.elim g (fun _ _ => 0)
  apply spectral_bound (Z := Z) (g := G) _ he hf _ _ _ hs hμ
  · rintro (i | k) hi
    · exact hi
    · exact False.elim hi
  · rintro (i | k) hi
    · exact hg i
    · exact False.elim hi
  · rintro (i | k) hi
    · exact hrow i
    · exact False.elim hi
  · apply Filter.eventually_all.mpr
    intro i
    by_cases h : p (.inl i) = 0
    · exact Filter.Eventually.of_forall fun x => by
        simpa [foldFace, Z, h] using sq_nonneg (x (.inl i))
    · have hpos := (hp i).lt_of_ne (Ne.symm h)
      filter_upwards [(continuous_apply (.inl i)).continuousAt.eventually (lt_mem_nhds hpos)]
        with x hx using (by simpa [foldFace, Z, h] using hx.le)

-- Uniqueness on a closed time interval needs only one Lipschitz bound on the two compact
-- trajectory images, not a globally Lipschitz field.
omit [DecidableEq J] in
private lemma trajectory_eq {f : (J → ℝ) → J → ℝ} (hf : ContDiff ℝ 1 f) {T : ℝ}
    {u x : ℝ → J → ℝ} (hu : IsMIntegralCurveOn (I := 𝓘(ℝ, J → ℝ)) u f (Icc 0 T))
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (f (x t)) t) (h₀ : u 0 = x 0) : EqOn u x (Icc 0 T) := by
  let S := u '' Icc 0 T ∪ x '' Icc 0 T
  have cx : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht.1).continuousAt.continuousWithinAt
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hu.continuousOn).union
    (isCompact_Icc.image_of_continuousOn cx)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    hf.locallyLipschitz.locallyLipschitzOn
  apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => S)
    (fun _ _ => hK) hu.continuousOn _ _ cx _ _ h₀
  · intro t ht
    exact (curve_iff.mp hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  · exact fun t ht => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self ht))
  · exact fun t ht => (hx t ht.1).hasDerivWithinAt
  · exact fun t ht => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self ht))

-- Transfer the two-sided existence and decay estimates to the interval-relative solution API.
private lemma stable_of_hurwitz {f : (J → ℝ) → J → ℝ} {p : J → ℝ} {A : Set (J → ℝ)}
    (hp : p ∈ A) (he : f p = 0) (hf : ContDiff ℝ 1 f) (hJ : (jac f p).IsHurwitz) :
    IsLocallyAsymptoticallyStableOn f A p := by
  obtain ⟨δ, C, α, hδ, hC, hα, hsol⟩ := LinearizedStability.exists_solution_and_decay_of_contDiffAt
    he (jac_deriv hf) hJ hf.contDiffAt
  refine ⟨hp, he, ?_, δ, hδ, ?_⟩
  · intro ε hε
    refine ⟨min δ (ε / C), lt_min hδ (div_pos hε hC), ?_⟩
    intro T _ u hu _ h₀ t ht
    obtain ⟨⟨x, hx₀, hx⟩, decay⟩ := hsol (u 0) (h₀.trans_le (min_le_left _ _))
    rw [trajectory_eq hf hu hx hx₀.symm ht]
    have hrad := (lt_div_iff₀ hC).mp (h₀.trans_le (min_le_right _ _))
    have hExp : Real.exp (-(α * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    calc ‖x t - p‖ ≤ C * Real.exp (-(α * t)) * ‖u 0 - p‖ := decay x hx hx₀ t ht.1
      _ ≤ C * 1 * ‖u 0 - p‖ := by gcongr
      _ < ε := by linarith
  · intro y _ hy
    obtain ⟨⟨x, hx₀, hx⟩, decay⟩ := hsol y hy
    refine ⟨⟨x, hx₀, curve_iff.mpr (fun t ht => (hx t ht).hasDerivWithinAt)⟩, ?_⟩
    intro u hu₀ hu
    have heq : u =ᶠ[atTop] x := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact trajectory_eq hf (hu.mono Icc_subset_Ici_self) hx (hu₀.trans hx₀.symm) ⟨ht, le_rfl⟩
    apply Tendsto.congr' heq.symm
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hExp := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun t ht => decay x hx hx₀ t ht)
    simpa using (hExp.const_mul C).mul_const ‖y - p‖

section Boundary

variable {n m : ℕ} (τ : Fin n)

-- The coordinate inclusion, including every chemical coordinate.
private def incl : ({i : Fin n // i ≠ τ} ⊕ Fin m) → Fin n ⊕ Fin m :=
  Sum.elim (fun i => .inl i.val) Sum.inr

-- Distinct resident coordinates give distinct directions of differentiation.
private lemma incl_injective : Function.Injective (incl (m := m) τ) := by
  rintro (i | i) (j | j) h <;> simp_all [incl, Subtype.ext_iff]

-- No resident coordinate maps to the omitted direction.
private lemma incl_ne (i : {i : Fin n // i ≠ τ} ⊕ Fin m) : incl τ i ≠ .inl τ := by
  rcases i with i | i
  · simpa [incl] using i.property
  · simp [incl]

-- Reading an included coordinate undoes the boundary embedding.
private lemma boundary_apply (r : ResidentState m τ) (i : {i : Fin n // i ≠ τ} ⊕ Fin m) :
    boundaryState τ r (incl τ i) = r i := by
  rcases i with i | i
  · simp [boundaryState, incl, i.property]
  · rfl

-- The resident field is evaluated at the same boundary state in both coordinate systems.
private lemma resident_apply (f : State n m → State n m) (r : ResidentState m τ)
    (i : {i : Fin n // i ≠ τ} ⊕ Fin m) :
    residentField τ f r i = f (boundaryState τ r) (incl τ i) := by
  cases i <;> rfl

-- Each component of the boundary embedding is zero or a coordinate projection.
private lemma boundary_smooth : ContDiff ℝ 1 (boundaryState (m := m) τ) := by
  apply contDiff_pi.mpr
  rintro (i | i)
  · by_cases hi : i = τ <;> simp only [boundaryState, Sum.elim_inl, hi, ↓reduceDIte] <;> fun_prop
  · change ContDiff ℝ 1 (fun x : ResidentState m τ => x (.inr i))
    fun_prop

-- Smoothness is preserved on restriction to the boundary.
private lemma resident_smooth {f : State n m → State n m} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (residentField τ f) := by
  apply contDiff_pi.mpr
  intro i
  simpa only [resident_apply, Function.comp_apply, Function.comp_def] using
    (contDiff_pi.mp hf (incl τ i)).comp (boundary_smooth τ)

-- The boundary embedding sends a resident coordinate line to the same line in the full space.
private lemma boundary_line (r : ResidentState m τ) (j : {i : Fin n // i ≠ τ} ⊕ Fin m) (t : ℝ) :
    boundaryState τ (r + t • Pi.single j 1) = boundaryState τ r + t • Pi.single (incl τ j) 1 := by
  have coord (k : {i : Fin n // i ≠ τ} ⊕ Fin m) :
      boundaryState τ (r + t • Pi.single j 1) (incl τ k) =
        (boundaryState τ r + t • Pi.single (incl τ j) 1 : State n m) (incl τ k) := by
    simp [boundary_apply, Pi.single_apply, (incl_injective τ).eq_iff]
  ext k
  rcases k with i | i
  · by_cases hi : i = τ
    · subst i
      simp [boundaryState, incl_ne τ j]
    · exact coord (.inl ⟨i, hi⟩)
  · exact coord (.inr i)

-- Differentiating along resident coordinate lines gives precisely the principal submatrix.
private lemma resident_entry {f : State n m → State n m} (hf : ContDiff ℝ 1 f)
    (r : ResidentState m τ) (i j : {i : Fin n // i ≠ τ} ⊕ Fin m) :
    jac (residentField τ f) r i j = jac f (boundaryState τ r) (incl τ i) (incl τ j) := by
  apply HasDerivAt.unique _ (along_coord hf (boundaryState τ r) (incl τ i) (incl τ j))
  simpa only [resident_apply, boundary_line] using along_coord (resident_smooth τ hf) r i j

-- When the extra component is zero, restriction preserves nonzero eigenvectors.
private lemma restricted_eigenvalue {f : State n m → State n m} (hf : ContDiff ℝ 1 f)
    (r : ResidentState m τ) {μ : ℂ} {v : (Fin n ⊕ Fin m) → ℂ} (hv : v ≠ 0)
    (ev : (jac f (boundaryState τ r)).map (algebraMap ℝ ℂ) *ᵥ v = μ • v) (hv₀ : v (.inl τ) = 0) :
    μ ∈ spectrum ℂ ((jac (residentField τ f) r).map (algebraMap ℝ ℂ)) := by
  apply spectrum_vec.mpr
  refine ⟨fun i => v (incl τ i), ?_, ?_⟩
  · intro h
    apply hv
    ext k
    rcases k with i | i
    · by_cases hi : i = τ
      · simpa [hi] using hv₀
      · exact congrFun h (.inl ⟨i, hi⟩)
    · exact congrFun h (.inr i)
  · ext i
    have h := congrFun ev (incl τ i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply] at h ⊢
    rw [Fintype.sum_eq_add_sum_subtype_ne _ τ] at h
    simpa [resident_entry τ hf, incl, hv₀] using h

end Boundary

/-- In a finite consumer-resource system with nonnegative abundances, positive dilution rates,
and continuously differentiable per capita growth, influx and uptake, let the resident
equilibrium obtained by omitting strain `τ` be hyperbolic and locally asymptotically stable.
Then the corresponding full boundary state is an equilibrium; it is not Lyapunov stable if its
invader growth exceeds the invader dilution, and it is locally asymptotically stable if growth
is strictly below dilution. Stability is relative to nonnegative strain abundances; chemical
coordinates are real. No conclusion is asserted at equality.

Source: E. Bakkeren, V. Piskovsky, M. N. Y. Lee, M. T. Jahn and K. R. Foster,
"Strain displacement in microbiomes via ecological competition", Nature Microbiology 10 (2025),
3122,
Results Eqs. (1)–(2) and Supplementary Information Theorem 1,
https://doi.org/10.1038/s41564-025-02162-w. -/
public theorem rareStrain_invasion_criterion (n m : ℕ) (τ : Fin n)
    (growth : Fin n → State n m → ℝ) (dilution : Fin n → ℝ)
    (influx : Fin m → State n m → ℝ) (uptake : Fin m → Fin n → State n m → ℝ)
    (hDilution : ∀ σ, 0 < dilution σ)
    (hGrowth : ∀ σ, ContDiff ℝ 1 (growth σ))
    (hInflux : ∀ i, ContDiff ℝ 1 (influx i))
    (hUptake : ∀ i σ, ContDiff ℝ 1 (uptake i σ))
    (r : ResidentState m τ)
    (hResident : IsLocallyAsymptoticallyStableOn
      (residentField τ (consumerResourceField growth dilution influx uptake))
      {r | ∀ σ : {σ : Fin n // σ ≠ τ}, 0 ≤ r (Sum.inl σ)} r)
    (hHyperbolic : IsHyperbolic
      (residentField τ (consumerResourceField growth dilution influx uptake)) r) :
    consumerResourceField growth dilution influx uptake (boundaryState τ r) = 0 ∧
    (dilution τ < growth τ (boundaryState τ r) →
      ¬ IsLyapunovStableOn (consumerResourceField growth dilution influx uptake)
        (admissibleStates n m) (boundaryState τ r)) ∧
    (growth τ (boundaryState τ r) < dilution τ →
      IsLocallyAsymptoticallyStableOn (consumerResourceField growth dilution influx uptake)
        (admissibleStates n m) (boundaryState τ r)) := by
  let F := consumerResourceField growth dilution influx uptake
  let q := boundaryState τ r
  let R := residentField τ F
  -- Measure each per capita rate relative to its positive dilution rate.
  let g := fun i (x : State n m) => (growth i x / dilution i - 1) * dilution i
  have hC : ContDiff ℝ 1 F := by
    apply contDiff_pi.mpr
    rintro (i | i) <;> simp only [F, consumerResourceField, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hg (i : Fin n) : ContDiff ℝ 1 (g i) :=
    (((hGrowth i).div_const _).sub contDiff_const).mul contDiff_const
  have row (i : Fin n) (x : State n m) : F x (.inl i) = x (.inl i) * g i x := by
    simp [F, g, consumerResourceField, sub_mul, (hDilution i).ne']
  obtain ⟨hp, he, hs, _⟩ := hResident
  have hq₀ : q (.inl τ) = 0 := by simp [q, boundaryState]
  have hq : q ∈ admissibleStates n m := by
    intro i
    by_cases h : i = τ
    · simp [h, hq₀]
    · simpa [q, boundaryState, h] using hp ⟨i, h⟩
  have hF : F q = 0 := by
    ext k
    rcases k with i | i
    · by_cases h : i = τ
      · subst i
        simp [row, hq₀]
      · exact congrFun he (.inl ⟨i, h⟩)
    · exact congrFun he (.inr i)
  have hdiag := factor_row hC (hg τ) hq₀ (row τ)
  refine ⟨hF, ?_, ?_⟩
  · intro hgt hstable
    have hle := orthant_bound g hq hF hC hg row hstable (mem_spectrum_of_row _ _ hdiag)
    change g τ q ≤ 0 at hle
    exact hle.not_gt (mul_pos (sub_pos.mpr ((one_lt_div (hDilution τ)).mpr hgt)) (hDilution τ))
  · intro hlt
    have hR : (jac R r).IsHurwitz := by
      intro μ hμ
      let gr := fun (i : {i : Fin n // i ≠ τ}) => g i.val ∘ boundaryState τ
      have rowR (i : {i : Fin n // i ≠ τ}) (x : ResidentState m τ) :
          R x (.inl i) = x (.inl i) * gr i x := by
        change F (boundaryState τ x) (.inl i.val) = _
        rw [row]
        simp [boundaryState, i.property, gr]
      have hle := orthant_bound gr hp he (resident_smooth τ hC)
        (fun i => (hg i.val).comp (boundary_smooth τ)) rowR hs hμ
      apply hle.lt_of_ne
      apply hHyperbolic μ
      rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
      convert hμ using 1
      congr 1
    apply stable_of_hurwitz hq hF hC
    intro μ hμ
    obtain ⟨v, hv, ev⟩ := spectrum_vec.mp hμ
    by_cases hv₀ : v (.inl τ) = 0
    · exact hR μ (restricted_eigenvalue τ hC r hv ev hv₀)
    · have hm := congrFun ev (.inl τ)
      rw [mulVec_row v hdiag] at hm
      change (g τ q : ℂ) * v (.inl τ) = μ * v (.inl τ) at hm
      rw [← mul_right_cancel₀ hv₀ hm, Complex.ofReal_re]
      -- In units of dilution time this diagonal entry is the relative growth minus one.
      have hrel : growth τ q / dilution τ < 1 := (div_lt_one (hDilution τ)).mpr hlt
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hrel) (hDilution τ)

end

end WantedExt.Biology.RareStrainInvasionWanted
