/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.CauchyGreen
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.MatrixEntries
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.SplittingNearIdentity
import MathlibExt.Analysis.Runge
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.ContinuousMap.Polynomial

/-!
# Splitting a matrix function on a convex overlap

Cartan's lemma for a holomorphic, invertible matrix function `G` on a convex open set containing the
overlap of two open sets (`exists_splitting`). Uniformly on a convex compact set, `G` is a limit of
entire matrix functions that are invertible everywhere: joined to a constant by
`G (z₀ + t (z - z₀))`, it is a product of factors near the identity, which are exponentials, and
their exponents are limits of polynomials. So `G` is a factor near the identity times an entire
invertible one.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

open Polynomial Set Filter Complex
open scoped Topology ComplexConjugate
open MathlibExt.Analysis.Complex.HartogsWanted

/-! ### Polynomial approximation on convex compact sets -/

/-- A point off a convex compact set is farther from some centre than all points of the set. -/
private theorem exists_center {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKne : K.Nonempty) {a : ℂ} (ha : a ∉ K) : ∃ c : ℂ, ∀ z ∈ K, ‖z - c‖ < ‖a - c‖ := by
  obtain ⟨k₀, hk₀, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hKne hK.isComplete hKc a
  have hinner := (norm_eq_iInf_iff_real_inner_le_zero hKc hk₀).1 hmin
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall a
  have hd : 0 < ‖a - k₀‖ ^ 2 := by
    have : a - k₀ ≠ 0 := sub_ne_zero.2 fun h => ha (h ▸ hk₀)
    positivity
  set d := a - k₀ with hddef
  let t : ℝ := (B ^ 2 + 1) / ‖d‖ ^ 2
  have ht : 0 < t := by positivity
  refine ⟨a - t • d, fun z hz => ?_⟩
  have h1 : inner ℝ d (z - k₀) ≤ 0 := hinner z hz
  have h2 : ‖z - a‖ ≤ B := by simpa [dist_eq_norm] using hB hz
  have h3 : inner ℝ (z - a) d ≤ -‖d‖ ^ 2 := by
    have e : z - a = (z - k₀) - d := by rw [hddef]; ring
    rw [e, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm]
    linarith
  have h4 : ‖z - (a - t • d)‖ ^ 2 = ‖z - a‖ ^ 2 + 2 * (t * inner ℝ (z - a) d) + ‖t • d‖ ^ 2 := by
    have e : z - (a - t • d) = (z - a) + t • d := by ring
    rw [e, norm_add_sq_real, inner_smul_right]
  have h5 : a - (a - t • d) = t • d := by ring
  rw [h5]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have h6 : t * ‖d‖ ^ 2 = B ^ 2 + 1 := div_mul_cancel₀ _ hd.ne'
  have h7 : ‖z - a‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h8 : t * inner ℝ (z - a) d ≤ t * -‖d‖ ^ 2 := mul_le_mul_of_nonneg_left h3 ht.le
  rw [h4]
  nlinarith

/-- The closed algebra of uniform limits of polynomials on `K`. -/
private def polyClosure (K : Set ℂ) [CompactSpace K] : Subalgebra ℂ C(K, ℂ) :=
  (polynomialFunctions K).topologicalClosure

private theorem poly_mem_polyClosure (K : Set ℂ) [CompactSpace K] (p : ℂ[X]) :
    p.toContinuousMapOn K ∈ polyClosure K :=
  Subalgebra.le_topologicalClosure _ ⟨p, trivial, rfl⟩

private theorem isClosed_polyClosure (K : Set ℂ) [CompactSpace K] :
    IsClosed (polyClosure K : Set C(K, ℂ)) :=
  Subalgebra.isClosed_topologicalClosure _

/-- A linear factor with root off the convex compact set `K` is invertible among the uniform limits
of polynomials on `K`. -/
private theorem exists_inv_linear {K : Set ℂ} [CompactSpace K] (hK : IsCompact K) (hKc : Convex ℝ K)
    {a : ℂ} (ha : a ∉ K) : ∃ u ∈ polyClosure K, ∀ x : K, u x * ((X - C a : ℂ[X]).eval x.1) = 1 := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, Subalgebra.zero_mem _, fun x => x.2.elim⟩
  obtain ⟨c, hc⟩ := exists_center hK hKc hKne ha
  have hac : a - c ≠ 0 := by
    obtain ⟨z, hz⟩ := hKne
    exact norm_pos_iff.1 ((norm_nonneg _).trans_lt (hc z hz))
  let w : ℂ[X] := (X - C c) * C (a - c)⁻¹
  let φ : C(K, ℂ) := w.toContinuousMapOn K
  have hφx : ∀ x : K, φ x = (x.1 - c) * (a - c)⁻¹ := fun x => by
    change w.eval x.1 = _
    simp [w]
  have hφ : ‖φ‖ < 1 := by
    rw [ContinuousMap.norm_lt_iff _ one_pos]
    intro x
    rw [hφx, norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one (norm_pos_iff.2 hac)]
    exact hc x.1 x.2
  have hsum : Summable fun n : ℕ => φ ^ n := summable_geometric_of_norm_lt_one hφ
  have hv : ∑' n : ℕ, φ ^ n ∈ polyClosure K := by
    refine (isClosed_polyClosure K).mem_of_tendsto hsum.hasSum
      (Filter.Eventually.of_forall fun s => ?_)
    exact Subalgebra.sum_mem _ fun n _ =>
      Subalgebra.pow_mem _ (poly_mem_polyClosure K w) n
  have hinv : (1 - φ) * ∑' n : ℕ, φ ^ n = 1 := mul_neg_geom_series φ hφ
  refine ⟨-(a - c)⁻¹ • ∑' n : ℕ, φ ^ n, Subalgebra.smul_mem _ hv _, fun x => ?_⟩
  have hx := congrArg (fun F : C(K, ℂ) => F x) hinv
  change (1 - φ x) * (∑' n : ℕ, φ ^ n) x = 1 at hx
  rw [hφx] at hx
  change (-(a - c)⁻¹ * (∑' n : ℕ, φ ^ n) x) * (X - C a : ℂ[X]).eval x.1 = 1
  rw [eval_sub, eval_X, eval_C, ← hx]
  field_simp
  ring

/-- A polynomial without zeros on the convex compact set `K` is invertible among the uniform limits
of polynomials on `K`. -/
private theorem exists_inv_of_eval_ne_zero {K : Set ℂ} [CompactSpace K] (hK : IsCompact K)
    (hKc : Convex ℝ K) (hKne : K.Nonempty) {q : ℂ[X]} (hq : ∀ z ∈ K, q.eval z ≠ 0) :
    ∃ u ∈ polyClosure K, ∀ x : K, u x * q.eval x.1 = 1 := by
  have hprod : ∀ m : Multiset ℂ, (∀ a ∈ m, a ∉ K) → ∃ u ∈ polyClosure K, ∀ x : K,
      u x * ((m.map fun a => (X - C a : ℂ[X])).prod).eval x.1 = 1 := by
    intro m
    induction m using Multiset.induction_on with
    | empty => exact fun _ => ⟨1, Subalgebra.one_mem _, fun x => by simp⟩
    | cons a m ih =>
      intro h
      obtain ⟨u, hu, hux⟩ := exists_inv_linear hK hKc (h a (Multiset.mem_cons_self a m))
      obtain ⟨v, hv, hvx⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
      refine ⟨u * v, Subalgebra.mul_mem _ hu hv, fun x => ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, ContinuousMap.mul_apply,
        mul_mul_mul_comm, hux, hvx, mul_one]
  have hq0 : q ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ := hKne
    exact hq z hz eval_zero
  obtain ⟨u, hu, hux⟩ := hprod q.roots fun a ha haK => hq a haK ((mem_roots hq0).1 ha)
  have hsplit := (IsAlgClosed.splits q).eq_prod_roots
  have hlead : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq0
  refine ⟨q.leadingCoeff⁻¹ • u, Subalgebra.smul_mem _ hu _, fun x => ?_⟩
  have e : q.eval x.1 =
      q.leadingCoeff * ((q.roots.map fun a => (X - C a : ℂ[X])).prod).eval x.1 := by
    conv_lhs => rw [hsplit]
    rw [eval_mul, eval_C]
  rw [e]
  change (q.leadingCoeff⁻¹ * u x) * _ = 1
  rw [mul_mul_mul_comm, inv_mul_cancel₀ hlead, one_mul]
  exact hux x

/-- **Polynomial approximation on convex compact sets.** A function analytic on a neighbourhood of
a convex compact set `K ⊆ ℂ` is a uniform limit on `K` of polynomials. -/
private theorem exists_polynomial_approx_of_convex {K U : Set ℂ} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hU : IsOpen U) (hKU : K ⊆ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℂ[X], ∀ z ∈ K, ‖f z - s.eval z‖ < ε := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun z hz => hz.elim⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨p, q, hq, hpq⟩ :=
    MathlibExt.Analysis.RungeWanted.ComplexAnalysis.runge K hK U hU hKU f hf (ε / 2) (half_pos hε)
  obtain ⟨u, hu, hux⟩ := exists_inv_of_eval_ne_zero hK hKc hKne hq
  have hmem : p.toContinuousMapOn K * u ∈ polyClosure K :=
    Subalgebra.mul_mem _ (poly_mem_polyClosure K p) hu
  obtain ⟨_, ⟨s, -, rfl⟩, hs⟩ := Metric.mem_closure_iff.1 hmem (ε / 2) (half_pos hε)
  refine ⟨s, fun z hz => ?_⟩
  have h1 := hpq z hz
  have h2 : ‖p.eval z * u ⟨z, hz⟩ - s.eval z‖ < ε / 2 := by
    have h := (ContinuousMap.dist_apply_le_dist (f := p.toContinuousMapOn K * u)
      (g := Polynomial.toContinuousMapOnAlgHom K s) ⟨z, hz⟩).trans_lt hs
    rwa [dist_eq_norm] at h
  have h3 : p.eval z / q.eval z = p.eval z * u ⟨z, hz⟩ := by
    rw [div_eq_iff (hq z hz), mul_assoc, hux ⟨z, hz⟩, mul_one]
  calc ‖f z - s.eval z‖ = ‖(f z - p.eval z / q.eval z) + (p.eval z * u ⟨z, hz⟩ - s.eval z)‖ := by
        rw [← h3, sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-! ### Approximation by entire invertible matrix functions -/

variable {r : ℕ}

section

open scoped Matrix.Norms.Operator

/-- Uniform approximation on `K` by entire matrix functions invertible everywhere. -/
private def Approx (K : Set ℂ) (u : ℂ → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ∀ ε > 0, ∃ E : ℂ → Matrix (Fin r) (Fin r) ℂ, Differentiable ℂ E ∧ (∀ z, IsUnit (E z)) ∧
    ∀ z ∈ K, ‖u z - E z‖ < ε

private theorem Approx.const (K : Set ℂ) {c : Matrix (Fin r) (Fin r) ℂ} (hc : IsUnit c) :
    Approx K fun _ => c := fun ε hε =>
  ⟨fun _ => c, differentiable_const c, fun _ => hc, fun _ _ => by simpa using hε⟩

private theorem Approx.mul {K : Set ℂ} {u v : ℂ → Matrix (Fin r) (Fin r) ℂ} (hu : Approx K u)
    (hv : Approx K v) {B : ℝ} (hB : 0 ≤ B) (huB : ∀ z ∈ K, ‖u z‖ ≤ B) (hvB : ∀ z ∈ K, ‖v z‖ ≤ B) :
    Approx K fun z => u z * v z := by
  intro ε hε
  let δ : ℝ := min 1 (ε / (2 * (B + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨E, hEd, hEu, hE⟩ := hu δ hδ
  obtain ⟨F, hFd, hFu, hF⟩ := hv δ hδ
  refine ⟨fun z => E z * F z, hEd.mul hFd, fun z => (hEu z).mul (hFu z), fun z hz => ?_⟩
  have h1 : ‖F z‖ ≤ B + 1 := by
    have h : F z = v z - (v z - F z) := (sub_sub_cancel _ _).symm
    rw [h]
    exact (norm_sub_le _ _).trans
      (add_le_add (hvB z hz) ((hF z hz).le.trans (min_le_left _ _)))
  have h2 : δ * (2 * (B + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have e : u z * v z - E z * F z = u z * (v z - F z) + (u z - E z) * F z := by noncomm_ring
  calc ‖u z * v z - E z * F z‖ ≤ ‖u z * (v z - F z)‖ + ‖(u z - E z) * F z‖ := by
        rw [e]
        exact norm_add_le _ _
    _ ≤ ‖u z‖ * ‖v z - F z‖ + ‖u z - E z‖ * ‖F z‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ B * ‖v z - F z‖ + ‖u z - E z‖ * (B + 1) :=
        add_le_add (mul_le_mul_of_nonneg_right (huB z hz) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    _ < ε := by nlinarith [hF z hz, hE z hz, norm_nonneg (v z - F z), norm_nonneg (u z - E z)]

/-- A local logarithm of matrices near the identity. -/
private theorem exists_local_log (r : ℕ) :
    ∃ (l : Matrix (Fin r) (Fin r) ℂ → Matrix (Fin r) (Fin r) ℂ) (δ : ℝ), 0 < δ ∧
      ∀ x, ‖x - 1‖ < δ → NormedSpace.exp (l x) = x ∧ DifferentiableAt ℂ l x := by
  let e : Matrix (Fin r) (Fin r) ℂ ≃L[ℂ] Matrix (Fin r) (Fin r) ℂ := ContinuousLinearEquiv.refl ℂ _
  have hcd : ContDiffAt ℂ 1 (NormedSpace.exp : Matrix (Fin r) (Fin r) ℂ → _) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (0 : Matrix (Fin r) (Fin r) ℂ)).contDiffAt
  have hder : HasFDerivAt (NormedSpace.exp : Matrix (Fin r) (Fin r) ℂ → _)
      (e : Matrix (Fin r) (Fin r) ℂ →L[ℂ] Matrix (Fin r) (Fin r) ℂ) 0 := hasFDerivAt_exp_zero
  let l := hcd.localInverse hder one_ne_zero
  have hl : ContDiffAt ℂ 1 l 1 := by
    have h := hcd.to_localInverse hder one_ne_zero
    rwa [NormedSpace.exp_zero] at h
  have h1 : ∀ᶠ x in 𝓝 (1 : Matrix (Fin r) (Fin r) ℂ), NormedSpace.exp (l x) = x := by
    have h := (hcd.hasStrictFDerivAt hder one_ne_zero).eventually_right_inverse
    rwa [NormedSpace.exp_zero] at h
  have h2 : ∀ᶠ x in 𝓝 (1 : Matrix (Fin r) (Fin r) ℂ), DifferentiableAt ℂ l x :=
    (hl.eventually (by simp)).mono fun x hx => hx.differentiableAt one_ne_zero
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  exact ⟨l, δ, hδ, fun x hx => h (by rwa [dist_eq_norm])⟩

/-- The operator norm is controlled by the entries. -/
private theorem exists_norm_le_of_entries (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (A : Matrix (Fin r) (Fin r) ℂ) (η : ℝ), (∀ i j, ‖A i j‖ ≤ η) → ‖A‖ ≤ C * η := by
  refine ⟨∑ i : Fin r, ∑ j : Fin r, ‖(Matrix.single i j 1 : Matrix (Fin r) (Fin r) ℂ)‖,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _, fun A η hA => ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have e : Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hA i j) (norm_nonneg _)

private theorem differentiableOn_of_entries {P : ℂ → Matrix (Fin r) (Fin r) ℂ} {s : Set ℂ}
    (hP : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) s) : DifferentiableOn ℂ P s := by
  have e : P = fun z => ∑ i, ∑ j, P z i j • Matrix.single i j (1 : ℂ) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (P z)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e]
  exact DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ =>
    (hP i j).smul_const _

/-- **Functions near the identity.** There is `δ > 0` such that a matrix function holomorphic near
a convex compact set `K` and within `δ` of the identity on `K` is a uniform limit on `K` of entire
matrix functions invertible everywhere. -/
private theorem exists_approx_of_near_one (r : ℕ) : ∃ δ > 0, ∀ {K U : Set ℂ}, IsCompact K →
    Convex ℝ K → IsOpen U → K ⊆ U → ∀ u : ℂ → Matrix (Fin r) (Fin r) ℂ, DifferentiableOn ℂ u U →
      (∀ z ∈ K, ‖u z - 1‖ < δ) → Approx K u := by
  obtain ⟨l, δ, hδ, hl⟩ := exists_local_log r
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_entries r
  refine ⟨δ, hδ, fun {K U} hK hKc hU hKU u hu hu1 ε hε => ?_⟩
  let V : Set ℂ := U ∩ u ⁻¹' Metric.ball 1 δ
  have hV : IsOpen V := hu.continuousOn.isOpen_inter_preimage hU Metric.isOpen_ball
  have hKV : K ⊆ V := fun z hz => ⟨hKU hz, by
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
    exact hu1 z hz⟩
  have hVδ : ∀ z ∈ V, ‖u z - 1‖ < δ := fun z hz => by
    have h : u z ∈ Metric.ball (1 : Matrix (Fin r) (Fin r) ℂ) δ := hz.2
    rwa [Metric.mem_ball, dist_eq_norm] at h
  let M : ℂ → Matrix (Fin r) (Fin r) ℂ := fun z => l (u z)
  have hMd : ∀ z ∈ V, DifferentiableAt ℂ M z := fun z hz =>
    (hl _ (hVδ z hz)).2.comp z (hu.differentiableAt (hU.mem_nhds hz.1))
  have hMe : ∀ z ∈ V, NormedSpace.exp (M z) = u z := fun z hz => (hl _ (hVδ z hz)).1
  have hent : ∀ i j, AnalyticOnNhd ℂ (fun z => M z i j) V := fun i j =>
    DifferentiableOn.analyticOnNhd (fun z hz =>
      ((((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap).differentiableAt).comp z
        (hMd z hz)).differentiableWithinAt) hV
  have hMK : ContinuousOn M K := fun z hz => (hMd z (hKV hz)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hMK).isBounded.subset_closedBall 0
  have hBM : ∀ z ∈ K, ‖M z‖ ≤ B := fun z hz => by
    simpa using hB ⟨z, hz, rfl⟩
  have hexpc : Continuous (NormedSpace.exp : Matrix (Fin r) (Fin r) ℂ → _) :=
    continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt
  obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : Matrix (Fin r) (Fin r) ℂ) (B + 1)).uniformContinuousOn_of_continuous
      hexpc.continuousOn) ε hε
  let η' : ℝ := min 1 (η / 2) / (C + 1)
  have hη' : 0 < η' := div_pos (lt_min one_pos (half_pos hη)) (by positivity)
  have hCη : C * η' ≤ min 1 (η / 2) := by
    have h : η' * (C + 1) = min 1 (η / 2) := div_mul_cancel₀ _ (by positivity)
    nlinarith
  choose p hp using fun i j => exists_polynomial_approx_of_convex hK hKc hV hKV (hent i j) hη'
  let P : ℂ → Matrix (Fin r) (Fin r) ℂ := fun z => Matrix.of fun i j => (p i j).eval z
  have hPd : Differentiable ℂ P := differentiableOn_univ.1
    (differentiableOn_of_entries fun i j => (p i j).differentiable.differentiableOn)
  refine ⟨fun z => NormedSpace.exp (P z), fun z =>
    ((NormedSpace.exp_analytic (𝕂 := ℂ) (P z)).differentiableAt).comp z (hPd z),
    fun z => Matrix.isUnit_exp _, fun z hz => ?_⟩
  have hMP : ‖M z - P z‖ ≤ min 1 (η / 2) :=
    (hC (M z - P z) η' fun i j => (hp i j z hz).le).trans hCη
  have h1 : M z ∈ Metric.closedBall (0 : Matrix (Fin r) (Fin r) ℂ) (B + 1) := by
    rw [mem_closedBall_zero_iff]
    linarith [hBM z hz]
  have h2 : P z ∈ Metric.closedBall (0 : Matrix (Fin r) (Fin r) ℂ) (B + 1) := by
    rw [mem_closedBall_zero_iff]
    have e : P z = M z - (M z - P z) := (sub_sub_cancel _ _).symm
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (hBM z hz) (hMP.trans (min_le_left _ _)))
  have h3 := hηε (M z) h1 (P z) h2 (by
    rw [dist_eq_norm]
    exact (hMP.trans (min_le_right _ _)).trans_lt (half_lt_self hη))
  rwa [dist_eq_norm, hMe z (hKV hz)] at h3

private theorem Approx.congr {K : Set ℂ} {u v : ℂ → Matrix (Fin r) (Fin r) ℂ} (hu : Approx K u)
    (h : ∀ z ∈ K, u z = v z) : Approx K v := fun ε hε => by
  obtain ⟨E, hEd, hEu, hE⟩ := hu ε hε
  exact ⟨E, hEd, hEu, fun z hz => by rw [← h z hz]; exact hE z hz⟩

/-- **Entire approximation on convex sets.** A holomorphic, invertible matrix function on a convex
open set `U` is, uniformly on each convex compact subset, a limit of entire matrix functions
invertible everywhere. -/
private theorem approx_of_convex {K U : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hKU : K ⊆ U) {G : ℂ → Matrix (Fin r) (Fin r) ℂ}
    (hG : DifferentiableOn ℂ G U) (hunit : ∀ z ∈ U, IsUnit (G z)) : Approx K G := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact fun ε _ => ⟨fun _ => 1, differentiable_const _, fun _ => isUnit_one, fun z hz => hz.elim⟩
  obtain ⟨δ, hδ, hnear⟩ := exists_approx_of_near_one r
  let I : Set ℝ := Set.Icc 0 1
  let γ : ℝ → ℂ → ℂ := fun t z => z₀ + (t : ℂ) * (z - z₀)
  have hγU : ∀ t ∈ I, ∀ z ∈ U, γ t z ∈ U := fun t ht z hz => by
    have h := hUc.add_smul_sub_mem (hKU hz₀) hz ht
    rwa [Complex.real_smul] at h
  have hγd : ∀ t, Differentiable ℂ (γ t) := fun t =>
    (((differentiable_id.sub_const z₀).const_mul (t : ℂ)).const_add z₀)
  let Gt : ℝ → ℂ → Matrix (Fin r) (Fin r) ℂ := fun t z => G (γ t z)
  have hGtu : ∀ t ∈ I, ∀ z ∈ U, IsUnit (Gt t z) := fun t ht z hz => hunit _ (hγU t ht z hz)
  have hGtd : ∀ t ∈ I, DifferentiableOn ℂ (Gt t) U := fun t ht z hz =>
    ((hG.differentiableAt (hU.mem_nhds (hγU t ht z hz))).comp z (hγd t z)).differentiableWithinAt
  let W : ℝ × ℝ × ℂ → Matrix (Fin r) (Fin r) ℂ := fun q =>
    Gt q.1 q.2.2 * Ring.inverse (Gt q.2.1 q.2.2)
  have hWc : ContinuousOn W (I ×ˢ I ×ˢ K) := by
    rintro ⟨t, s, z⟩ ⟨ht, hs, hz⟩
    have hc : ∀ t' ∈ I, ContinuousAt (fun q : ℝ × ℂ => G (z₀ + (q.1 : ℂ) * (q.2 - z₀))) (t', z) :=
      fun t' ht' => by
        have h1 : ContinuousAt G (z₀ + (t' : ℂ) * (z - z₀)) :=
          (hG.differentiableAt (hU.mem_nhds (hγU t' ht' z (hKU hz)))).continuousAt
        have h2 : Continuous fun q : ℝ × ℂ => z₀ + (q.1 : ℂ) * (q.2 - z₀) := by fun_prop
        exact ContinuousAt.comp (f := fun q : ℝ × ℂ => z₀ + (q.1 : ℂ) * (q.2 - z₀)) h1
          h2.continuousAt
    have ha : ContinuousAt (fun q : ℝ × ℝ × ℂ => Gt q.1 q.2.2) (t, s, z) :=
      ContinuousAt.comp (g := fun q : ℝ × ℂ => G (z₀ + (q.1 : ℂ) * (q.2 - z₀)))
        (f := fun q : ℝ × ℝ × ℂ => (q.1, q.2.2)) (x := (t, s, z)) (hc t ht)
        (by fun_prop : Continuous fun q : ℝ × ℝ × ℂ => (q.1, q.2.2)).continuousAt
    have hb : ContinuousAt (fun q : ℝ × ℝ × ℂ => Gt q.2.1 q.2.2) (t, s, z) :=
      ContinuousAt.comp (g := fun q : ℝ × ℂ => G (z₀ + (q.1 : ℂ) * (q.2 - z₀)))
        (f := fun q : ℝ × ℝ × ℂ => (q.2.1, q.2.2)) (x := (t, s, z)) (hc s hs)
        (by fun_prop : Continuous fun q : ℝ × ℝ × ℂ => (q.2.1, q.2.2)).continuousAt
    have hinv : ContinuousAt (Ring.inverse : Matrix (Fin r) (Fin r) ℂ → _) (Gt s z) :=
      (differentiableAt_inverse (𝕜 := ℂ) (hGtu s hs z (hKU hz))).continuousAt
    exact (ha.mul (ContinuousAt.comp (f := fun q : ℝ × ℝ × ℂ => Gt q.2.1 q.2.2) hinv
      hb)).continuousWithinAt
  have hIc : IsCompact I := isCompact_Icc
  obtain ⟨η, hη, hηδ⟩ := Metric.uniformContinuousOn_iff.1
    ((hIc.prod (hIc.prod hK)).uniformContinuousOn_of_continuous hWc) δ hδ
  have hclose : ∀ t ∈ I, ∀ s ∈ I, |t - s| < η → ∀ z ∈ K, ‖W (t, s, z) - 1‖ < δ := by
    intro t ht s hs hts z hz
    have h := hηδ (t, s, z) ⟨ht, hs, hz⟩ (s, s, z) ⟨hs, hs, hz⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      exact hts)
    have h1 : W (s, s, z) = 1 := Ring.mul_inverse_cancel _ (hGtu s hs z (hKU hz))
    rwa [h1, dist_eq_norm] at h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmem : ∀ k : ℕ, k ≤ n + 1 → (k : ℝ) / (n + 1) ∈ I := fun k hk =>
    ⟨by positivity, (div_le_one hN).2 (by exact_mod_cast hk)⟩
  have hchain : ∀ k : ℕ, k ≤ n + 1 → Approx K (Gt ((k : ℝ) / (n + 1))) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine (Approx.const K (hunit z₀ (hKU hz₀))).congr fun z _ => ?_
      simp [Gt, γ]
    | succ k ih =>
      intro hk
      have hs := hmem k (by omega)
      have ht := hmem (k + 1) hk
      set s : ℝ := (k : ℝ) / (n + 1) with hsdef
      set t : ℝ := ((k + 1 : ℕ) : ℝ) / (n + 1) with htdef
      have hts : |t - s| < η := by
        have e : t - s = 1 / ((n : ℝ) + 1) := by
          rw [htdef, hsdef]
          push_cast
          ring
        rw [e, abs_of_pos (by positivity)]
        exact hn
      have hWd : DifferentiableOn ℂ (fun z => W (t, s, z)) U := fun z hz =>
        (((hGtd t ht).differentiableAt (hU.mem_nhds hz)).mul
          ((differentiableAt_inverse (𝕜 := ℂ) (hGtu s hs z hz)).comp z
            ((hGtd s hs).differentiableAt (hU.mem_nhds hz)))).differentiableWithinAt
      have h1 : Approx K fun z => W (t, s, z) :=
        hnear hK hKc hU hKU _ hWd (hclose t ht s hs hts)
      obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn (hWd.continuousOn.mono hKU)
      obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn ((hGtd s hs).continuousOn.mono hKU)
      refine (h1.mul (ih (by omega)) (B := max 0 (max B₁ B₂)) (le_max_left _ _)
        (fun z hz => (hB₁ z hz).trans ((le_max_left _ _).trans (le_max_right _ _)))
        (fun z hz => (hB₂ z hz).trans ((le_max_right _ _).trans (le_max_right _ _)))).congr
          fun z hz => ?_
      change Gt t z * Ring.inverse (Gt s z) * Gt s z = Gt t z
      rw [mul_assoc, Ring.inverse_mul_cancel _ (hGtu s hs z (hKU hz)), mul_one]
  refine (hchain (n + 1) le_rfl).congr fun z _ => ?_
  have e : ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) = 1 := by
    push_cast
    exact div_self hN.ne'
  rw [e]
  simp [Gt, γ]

end

/-! ### Splitting -/

open scoped Matrix.Norms.Operator in
/-- For `G` continuous and invertible on a compact set, matrices uniformly close to `G` are
invertible there, and `G E⁻¹` is close to the identity. -/
private theorem exists_close_near_one {K : Set ℂ} (hK : IsCompact K)
    {G : ℂ → Matrix (Fin r) (Fin r) ℂ} (hGc : ContinuousOn G K) (hunit : ∀ z ∈ K, IsUnit (G z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ K, ∀ E : Matrix (Fin r) (Fin r) ℂ, ‖G z - E‖ < δ →
      E.det ≠ 0 ∧ ∀ i j, ‖(G z * E⁻¹ - 1) i j‖ ≤ ε := by
  have hc : ∀ (A : Matrix (Fin r) (Fin r) ℂ) i j, ‖A i j‖ ≤ ‖A‖ := fun A i j => by
    have h : ‖A i j‖₊ ≤ ‖A‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact (Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => zero_le)
        (Finset.mem_univ j)).trans
          (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i))
    exact h
  have hinvc : ContinuousOn (fun z => Ring.inverse (G z)) K := fun z hz =>
    ((differentiableAt_inverse (𝕜 := ℂ) (hunit z hz)).continuousAt).comp_continuousWithinAt
      (hGc z hz)
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hinvc
  let B : ℝ := max 1 B₀
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB : ∀ z ∈ K, ‖Ring.inverse (G z)‖ ≤ B := fun z hz => (hB₀ z hz).trans (le_max_right _ _)
  let δ : ℝ := min (1 / (2 * B)) (ε / (2 * B))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδB : δ * B ≤ 1 / 2 := by
    have h : δ * (2 * B) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
    linarith
  have hδε : δ * (2 * B) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨δ, hδ, fun z hz E hE => ?_⟩
  have hGG : G z * Ring.inverse (G z) = 1 := Ring.mul_inverse_cancel _ (hunit z hz)
  have hGG' : Ring.inverse (G z) * G z = 1 := Ring.inverse_mul_cancel _ (hunit z hz)
  have hEu : IsUnit E := by
    have hlt : ‖Ring.inverse (G z) * (G z - E)‖ < 1 := by
      calc ‖Ring.inverse (G z) * (G z - E)‖ ≤ ‖Ring.inverse (G z)‖ * ‖G z - E‖ := norm_mul_le _ _
        _ ≤ B * δ := mul_le_mul (hB z hz) hE.le (norm_nonneg _) (by positivity)
        _ < 1 := by linarith
    have e : E = G z * (1 - Ring.inverse (G z) * (G z - E)) := by
      rw [mul_sub, mul_one, ← mul_assoc, hGG, one_mul, sub_sub_cancel]
    rw [e]
    exact (hunit z hz).mul (isUnit_one_sub_of_norm_lt_one hlt)
  refine ⟨((Matrix.isUnit_iff_isUnit_det E).1 hEu).ne_zero, fun i j => ?_⟩
  rw [Matrix.nonsing_inv_eq_ringInverse]
  set X := Ring.inverse E with hX
  have hEX : E * X = 1 := Ring.mul_inverse_cancel _ hEu
  have hXE : X * E = 1 := Ring.inverse_mul_cancel _ hEu
  have hXeq : X = Ring.inverse (G z) + X * (G z - E) * Ring.inverse (G z) := by
    rw [mul_sub, sub_mul, hXE, one_mul, mul_assoc, hGG, mul_one, add_sub_cancel]
  have hXle : ‖X‖ ≤ 2 * B := by
    have h : ‖X‖ ≤ B + ‖X‖ * δ * B := by
      calc ‖X‖ = ‖Ring.inverse (G z) + X * (G z - E) * Ring.inverse (G z)‖ := by rw [← hXeq]
        _ ≤ ‖Ring.inverse (G z)‖ + ‖X * (G z - E) * Ring.inverse (G z)‖ := norm_add_le _ _
        _ ≤ B + ‖X‖ * δ * B := by
            refine add_le_add (hB z hz) ((norm_mul_le _ _).trans ?_)
            refine mul_le_mul ((norm_mul_le _ _).trans ?_) (hB z hz) (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hE.le (norm_nonneg _)
    have h2 : ‖X‖ * δ * B ≤ ‖X‖ * (1 / 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hδB (norm_nonneg _)
    linarith
  have hGX : G z * X - 1 = (G z - E) * X := by rw [sub_mul, hEX]
  rw [hGX]
  exact (hc _ i j).trans (((norm_mul_le _ _).trans
    (mul_le_mul hE.le hXle (norm_nonneg _) hδ.le)).trans hδε)

/-- For `G` continuous and invertible on a compact set, `G E⁻¹` is near `1` when `E` is near `G`. -/
theorem exists_mul_inv_near_one {K : Set ℂ} (hK : IsCompact K) {G : ℂ → Matrix (Fin r) (Fin r) ℂ}
    (hGc : ContinuousOn G K) (hunit : ∀ z ∈ K, IsUnit (G z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ K, ∀ E : Matrix (Fin r) (Fin r) ℂ, (∀ i j, ‖(G z - E) i j‖ ≤ δ) →
      E.det ≠ 0 ∧ ∀ i j, ‖(G z * E⁻¹ - 1) i j‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := exists_close_near_one hK hGc hunit hε
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_entries r
  refine ⟨δ / (C + 1), by positivity, fun z hz E hE => h z hz E ((hC _ _ hE).trans_lt ?_)⟩
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

open scoped Matrix.Norms.Operator in
/-- Cartan's lemma on a convex overlap: `F₁ = F₂ G` for every holomorphic invertible `G`. -/
theorem exists_splitting {O K U₁ U₂ : Set ℂ} (hO : IsOpen O) (hOc : Convex ℝ O)
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKO : K ⊆ O) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hUK : U₁ ∩ U₂ ⊆ K) {χ κ : ℂ → ℂ} (hχ : ContDiff ℝ 2 χ) (hκ : ContDiff ℝ 1 κ) {M : ℝ}
    (hκK : tsupport κ ⊆ K) (hχM : ∀ z, ‖χ z‖ ≤ M) (hdχM : ∀ z, ‖barDeriv χ z‖ ≤ M)
    (hκM : ∀ z, ‖κ z‖ ≤ 1) (hκ1 : ∀ z ∈ U₁ ∩ U₂, κ z = 1)
    (h1 : ∀ z ∈ U₁, z ∈ U₂ ∨ χ =ᶠ[𝓝 z] fun _ => 0)
    (h2 : ∀ z ∈ U₂, z ∈ U₁ ∨ χ =ᶠ[𝓝 z] fun _ => 1)
    {G : ℂ → Matrix (Fin r) (Fin r) ℂ} (hG : ∀ i j, DifferentiableOn ℂ (fun z => G z i j) O)
    (hdet : ∀ z ∈ O, (G z).det ≠ 0) :
    ∃ F₁ F₂ : ℂ → Matrix (Fin r) (Fin r) ℂ,
      (∀ i j, DifferentiableOn ℂ (fun z => F₁ z i j) U₁) ∧
      (∀ i j, DifferentiableOn ℂ (fun z => F₂ z i j) U₂) ∧
      (∀ z ∈ U₁, (F₁ z).det ≠ 0) ∧ (∀ z ∈ U₂, (F₂ z).det ≠ 0) ∧
      ∀ z ∈ U₁ ∩ U₂, F₁ z = F₂ z * G z := by
  obtain ⟨ε, hε, hsplit⟩ :=
    exists_splitting_near_one r hK hU₁ hU₂ hUK hχ hκ hκK hχM hdχM hκM hκ1 h1 h2
  have hGd : DifferentiableOn ℂ G O := differentiableOn_of_entries hG
  have hGu : ∀ z ∈ O, IsUnit (G z) := fun z hz =>
    (Matrix.isUnit_iff_isUnit_det (G z)).2 (isUnit_iff_ne_zero.2 (hdet z hz))
  obtain ⟨δ, hδ, hclose⟩ := exists_close_near_one hK (hGd.continuousOn.mono hKO)
    (fun z hz => hGu z (hKO hz)) hε
  obtain ⟨E, hEd, hEu, hE⟩ := approx_of_convex hK hKc hO hOc hKO hGd hGu δ hδ
  have hEd' : ∀ i j, Differentiable ℂ fun z => E z i j := fun i j z =>
    (((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap).differentiableAt).comp z (hEd z)
  obtain ⟨F₁, F₂, hF₁, hF₂, hd₁, hd₂, hF, -⟩ := hsplit G E
    (fun z hz => entriesAnalyticAt_of_differentiableOn hO hG (hKO hz))
    (fun z _ i j => (hEd' i j).analyticAt z) fun z hz => hclose z hz (E z) (hE z hz)
  refine ⟨fun z => F₁ z * E z, F₂, fun i j => ?_, hF₂, fun z hz => ?_, hd₂, hF⟩
  · simp only [Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun k _ => (hF₁ i k).mul (hEd' k j).differentiableOn
  · change (F₁ z * E z).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero (hd₁ z hz) ((Matrix.isUnit_iff_isUnit_det (E z)).1 (hEu z)).ne_zero

end MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal
