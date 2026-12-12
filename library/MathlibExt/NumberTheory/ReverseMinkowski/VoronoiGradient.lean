/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The Gaussian mass of a Voronoi cell near a local minimum

Let `L` be a full-rank lattice in a finite-dimensional real inner product space `E` and `s > 0`.
This file proves that if `L` is a local minimum of `A ↦ gaussMass s (voronoiCell (A L))` over
determinant-one linear maps `A` near the identity, then the Voronoi cell of `L` is in isotropic
Gaussian position (Theorem 3.1 and the first half of Theorem 4.12 of Regev and
Stephens-Davidowitz).

## Main results

* `exists_voronoiCell_inclusions`: Claim 3.3. There is `ν > 1` such that for every `A` with
  `‖A - 1‖ < 1 / ν`, both `A V(L)` and `V(A L)` lie between `(1 - ν ‖A - 1‖) V(L)` and
  `(1 + ν ‖A - 1‖) V(L)`.
* `continuousAt_gaussMass_voronoiCell_map`: `A ↦ gaussMass s (voronoiCell (A L))` is continuous
  at the identity.
* `gaussMass_voronoiCell_map_le`: for `|det A| = 1` near the identity,
  `gaussMass s (V(A L)) ≤ gaussMass s (A V(L)) + C ‖A - 1‖²`.
* `isGaussIsotropic_of_isLocalMin`: a local minimum of the Voronoi mass over determinant-one
  maps has its Voronoi cell in isotropic Gaussian position.

The proof follows the paper: the Voronoi cells `V(A L)` and `A V(L)` are fundamental domains of
`A L`, the function `x ↦ exp (-π dist(x, A L)² / s²)` is `A L`-periodic and agrees with the
Gaussian weight on `V(A L)`, so the two Gaussian masses differ by a second-order term. Along the
shears `x ↦ x + ε ⟪v, x⟫ u` with `⟪v, u⟫ = 0`, which have determinant one, the derivative of
`ε ↦ gaussMass s (A_ε V(L))` must then vanish, and this forces the second-moment form of the
Gaussian weight on `V(L)` to be a positive multiple of the inner product.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199(1),
  2024 (arXiv:1611.05979), Section 3 and Theorem 4.12.
-/

@[expose] public section

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

open Module MeasureTheory Filter Real
open scoped RealInnerProductSpace Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Elementary facts on Voronoi cells -/

private lemma mem_voronoiCell {L : Submodule ℤ E} {x : E} :
    x ∈ voronoiCell L ↔ ∀ y ∈ L, ⟪x, y⟫ ≤ ‖y‖ ^ 2 / 2 := Iff.rfl

private lemma mem_voronoiCell_iff_norm_le {L : Submodule ℤ E} {x : E} :
    x ∈ voronoiCell L ↔ ∀ y ∈ L, ‖x‖ ≤ ‖x - y‖ := by
  rw [mem_voronoiCell]
  refine forall₂_congr fun y _ => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

private lemma convex_voronoiCell (L : Submodule ℤ E) : Convex ℝ (voronoiCell L) := by
  intro x hx z hz a b ha hb hab
  rw [mem_voronoiCell] at hx hz ⊢
  intro y hy
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left (hx y hy) ha
  have h2 := mul_le_mul_of_nonneg_left (hz y hy) hb
  have h3 : a * (‖y‖ ^ 2 / 2) + b * (‖y‖ ^ 2 / 2) = ‖y‖ ^ 2 / 2 := by
    rw [← add_mul, hab, one_mul]
  linarith

private lemma isClosed_voronoiCell (L : Submodule ℤ E) : IsClosed (voronoiCell L) := by
  have : voronoiCell L = ⋂ y ∈ (L : Set E), {x : E | ⟪x, y⟫ ≤ ‖y‖ ^ 2 / 2} := by
    ext x
    simp [mem_voronoiCell]
  rw [this]
  exact isClosed_biInter fun y _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

private lemma smul_mem_voronoiCell {L : Submodule ℤ E} {x : E} (hx : x ∈ voronoiCell L)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t • x ∈ voronoiCell L := by
  rw [mem_voronoiCell] at hx ⊢
  intro y hy
  rw [real_inner_smul_left]
  have := hx y hy
  rcases le_total 0 ⟪x, y⟫ with h | h
  · nlinarith
  · nlinarith [sq_nonneg ‖y‖]

private lemma closedBall_subset_voronoiCell {L : Submodule ℤ E} {r : ℝ}
    (hr : ∀ y ∈ L, y ≠ 0 → r ≤ ‖y‖) : Metric.closedBall (0 : E) (r / 2) ⊆ voronoiCell L := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  rw [mem_voronoiCell]
  intro y hy
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  · have h1 := real_inner_le_norm x y
    have h2 := hr y hy hy0
    have h3 : ‖x‖ * ‖y‖ ≤ r / 2 * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have h4 := mul_le_mul_of_nonneg_right h2 (norm_nonneg y)
    nlinarith

private lemma smul_voronoiCell_subset {L : Submodule ℤ E} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a • voronoiCell L ⊆ b • voronoiCell L := by
  intro w hw
  obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.1 hw
  rcases (ha.trans hab).eq_or_lt with hb | hb
  · have ha0 : a = 0 := le_antisymm (hb ▸ hab) ha
    exact Set.mem_smul_set.2 ⟨x, hx, by rw [← hb, ha0]⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hb.ne', smul_smul]
    refine smul_mem_voronoiCell hx (by positivity) ?_
    rw [inv_mul_le_iff₀ hb, mul_one]
    exact hab

/-- The basic convexity step of Claim 3.3: if `V` contains the ball of radius `ρ`, then moving a
point `(1 - δ) x` of `(1 - δ) V` by at most `δ ρ` stays in `V`. -/
private lemma sub_smul_add_mem_voronoiCell {L : Submodule ℤ E} {ρ δ : ℝ}
    (hball : Metric.closedBall (0 : E) ρ ⊆ voronoiCell L) {x d : E} (hx : x ∈ voronoiCell L)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hd : ‖d‖ ≤ δ * ρ) : (1 - δ) • x + d ∈ voronoiCell L := by
  rcases hδ0.eq_or_lt with rfl | hδ
  · have : d = 0 := norm_le_zero_iff.1 (by simpa using hd)
    simpa [this] using hx
  · have hd' : δ⁻¹ • d ∈ voronoiCell L := by
      apply hball
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ,
        inv_mul_le_iff₀ hδ]
      exact hd
    have := convex_voronoiCell L hx hd' (a := 1 - δ) (b := δ) (by linarith) hδ.le (by ring)
    rwa [smul_inv_smul₀ hδ.ne'] at this

private lemma norm_apply_sub_le (A : E →L[ℝ] E) (x : E) :
    ‖A x - x‖ ≤ ‖A - ContinuousLinearMap.id ℝ E‖ * ‖x‖ := by
  simpa using (A - ContinuousLinearMap.id ℝ E).le_opNorm x

omit [InnerProductSpace ℝ E] in
private lemma gaussWeight_pos (s : ℝ) (x : E) : 0 < gaussWeight s x := Real.exp_pos _

omit [InnerProductSpace ℝ E] in
private lemma gaussWeight_le_one (s : ℝ) (x : E) : gaussWeight s x ≤ 1 := by
  unfold gaussWeight
  rw [Real.exp_le_one_iff]
  have : 0 ≤ π * ‖x‖ ^ 2 / s ^ 2 := by positivity
  have e : -π * ‖x‖ ^ 2 / s ^ 2 = -(π * ‖x‖ ^ 2 / s ^ 2) := by ring
  linarith

omit [InnerProductSpace ℝ E] in
private lemma continuous_gaussWeight (s : ℝ) : Continuous (gaussWeight s : E → ℝ) := by
  unfold gaussWeight
  fun_prop

private lemma infDist_eq_norm_of_mem_voronoiCell {L : Submodule ℤ E} {x : E}
    (hx : x ∈ voronoiCell L) : Metric.infDist x (L : Set E) = ‖x‖ := by
  apply le_antisymm
  · simpa using Metric.infDist_le_dist_of_mem (x := x) (L.zero_mem : (0 : E) ∈ (L : Set E))
  · rw [Metric.le_infDist ⟨0, L.zero_mem⟩]
    intro y hy
    rw [dist_eq_norm]
    exact mem_voronoiCell_iff_norm_le.1 hx y hy

omit [InnerProductSpace ℝ E] in
private lemma infDist_add_le (S : Submodule ℤ E) {g : E} (hg : g ∈ S) (x : E) :
    Metric.infDist (g + x) (S : Set E) ≤ Metric.infDist x (S : Set E) := by
  rw [Metric.le_infDist ⟨0, S.zero_mem⟩]
  intro y hy
  calc Metric.infDist (g + x) (S : Set E) ≤ dist (g + x) (g + y) :=
        Metric.infDist_le_dist_of_mem (S.add_mem hg hy)
    _ = dist x y := dist_add_left g x y

omit [InnerProductSpace ℝ E] in
private lemma infDist_add_eq (S : Submodule ℤ E) {g : E} (hg : g ∈ S) (x : E) :
    Metric.infDist (g + x) (S : Set E) = Metric.infDist x (S : Set E) := by
  refine le_antisymm (infDist_add_le S hg x) ?_
  have := infDist_add_le S (S.neg_mem hg) (g + x)
  rwa [neg_add_cancel_left] at this

private lemma smul_subset_closedBall {S : Set E} {R t : ℝ}
    (hS : S ⊆ Metric.closedBall 0 R) (ht0 : 0 ≤ t) (ht : t ≤ 2) (hR : 0 ≤ R) :
    t • S ⊆ Metric.closedBall 0 (2 * R) := by
  intro w hw
  obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.1 hw
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
  have := mem_closedBall_zero_iff.1 (hS hx)
  nlinarith [norm_nonneg x]

private lemma exp_sub_exp_le {u v : ℝ} (hu : u ≤ 0) (hvu : v ≤ u) : rexp u - rexp v ≤ u - v := by
  have h1 := Real.add_one_le_exp (v - u)
  have h2 : rexp u * rexp (v - u) = rexp v := by rw [← Real.exp_add]; congr 1; ring
  have h3 : rexp u ≤ 1 := Real.exp_le_one_iff.2 hu
  have h4 : 0 < rexp u := Real.exp_pos u
  nlinarith [mul_le_mul_of_nonneg_left h1 h4.le, mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hvu)]

private lemma one_add_pow_sub_one_sub_pow_le (n : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (1 + δ) ^ n - (1 - δ) ^ n ≤ n * 2 ^ n * δ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hA : (1 - δ) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hC : (1 - δ) ^ k ≤ (1 + δ) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have e : (1 + δ) ^ (k + 1) - (1 - δ) ^ (k + 1) =
        (1 + δ) * ((1 + δ) ^ k - (1 - δ) ^ k) + 2 * δ * (1 - δ) ^ k := by ring
    rw [e]
    push_cast
    have hX : 0 ≤ (1 + δ) ^ k - (1 - δ) ^ k := by linarith
    have h3 : (1 + δ) * ((1 + δ) ^ k - (1 - δ) ^ k) ≤ 2 * ((1 + δ) ^ k - (1 - δ) ^ k) :=
      mul_le_mul_of_nonneg_right (by linarith) hX
    have h4 : 2 * δ * (1 - δ) ^ k ≤ 2 * δ * 2 ^ k :=
      mul_le_mul_of_nonneg_left (hA.trans h2) (by positivity)
    rw [pow_succ]
    nlinarith

/-! ### The integrand along shears -/

private lemma hasDerivAt_quad (a0 a1 a2 ε : ℝ) :
    HasDerivAt (fun t : ℝ => a0 + (a1 * t + a2 * t ^ 2)) (a1 + a2 * (2 * ε)) ε := by
  have := (((hasDerivAt_id' ε).const_mul a1).add ((hasDerivAt_pow 2 ε).const_mul a2)).const_add a0
  exact this.congr_deriv (by simp)

/-- The Gaussian integrand along the shear `x ↦ x + ε ⟪v, x⟫ u`, written as an explicit
quadratic exponent in `ε`. -/
private noncomputable def shearIntegrand (s : ℝ) (u v x : E) (ε : ℝ) : ℝ :=
  (s ^ finrank ℝ E)⁻¹ * rexp (-π * ‖x‖ ^ 2 / s ^ 2 +
    (-π * (2 * (⟪v, x⟫ * ⟪x, u⟫)) / s ^ 2 * ε + -π * (⟪v, x⟫ ^ 2 * ‖u‖ ^ 2) / s ^ 2 * ε ^ 2))

private noncomputable def shearIntegrandDeriv (s : ℝ) (u v x : E) (ε : ℝ) : ℝ :=
  shearIntegrand s u v x ε * (-π * (2 * (⟪v, x⟫ * ⟪x, u⟫)) / s ^ 2 +
    -π * (⟪v, x⟫ ^ 2 * ‖u‖ ^ 2) / s ^ 2 * (2 * ε))

private lemma hasDerivAt_shearIntegrand (s : ℝ) (u v x : E) (ε : ℝ) :
    HasDerivAt (shearIntegrand s u v x) (shearIntegrandDeriv s u v x ε) ε := by
  have hq := hasDerivAt_quad (-π * ‖x‖ ^ 2 / s ^ 2) (-π * (2 * (⟪v, x⟫ * ⟪x, u⟫)) / s ^ 2)
    (-π * (⟪v, x⟫ ^ 2 * ‖u‖ ^ 2) / s ^ 2) ε
  have := hq.exp.const_mul ((s ^ finrank ℝ E)⁻¹)
  unfold shearIntegrandDeriv shearIntegrand
  convert this using 1
  ring

private lemma continuous_shearIntegrand (s : ℝ) (u v : E) :
    Continuous fun p : ℝ × E => shearIntegrand s u v p.2 p.1 := by
  unfold shearIntegrand
  fun_prop

private lemma continuous_shearIntegrandDeriv (s : ℝ) (u v : E) :
    Continuous fun p : ℝ × E => shearIntegrandDeriv s u v p.2 p.1 := by
  unfold shearIntegrandDeriv
  exact (continuous_shearIntegrand s u v).mul (by fun_prop)

private lemma shearIntegrand_zero (s : ℝ) (u v x : E) :
    shearIntegrand s u v x 0 = (s ^ finrank ℝ E)⁻¹ * gaussWeight s x := by
  simp [shearIntegrand, gaussWeight]

private lemma shearIntegrandDeriv_zero (s : ℝ) (u v x : E) :
    shearIntegrandDeriv s u v x 0 =
      (-2 * π * (s ^ finrank ℝ E)⁻¹ / s ^ 2) * (gaussWeight s x * (⟪x, u⟫ * ⟪x, v⟫)) := by
  rw [shearIntegrandDeriv, shearIntegrand_zero, real_inner_comm x v]
  ring

variable [FiniteDimensional ℝ E]

private lemma finite_inter_closedBall (L : Submodule ℤ E) [DiscreteTopology L] (x : E)
    (ρ : ℝ) : (Metric.closedBall x ρ ∩ (L : Set E)).Finite :=
  Metric.finite_isBounded_inter_isClosed (SetLike.isDiscrete_iff_discreteTopology.mpr ‹_›)
    Metric.isBounded_closedBall L.toAddSubgroup.isClosed_of_discreteTopology

private lemma exists_pos_le_norm (L : Submodule ℤ E) [DiscreteTopology L] :
    ∃ r > 0, ∀ y ∈ L, y ≠ 0 → r ≤ ‖y‖ := by
  classical
  have hmem : ∀ y : E, y ∈ (finite_inter_closedBall L 0 1).toFinset.filter (· ≠ 0) ↔
      (‖y‖ ≤ 1 ∧ y ∈ L) ∧ y ≠ 0 := by
    intro y
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
      mem_closedBall_zero_iff, SetLike.mem_coe]
  rcases ((finite_inter_closedBall L 0 1).toFinset.filter (· ≠ 0)).eq_empty_or_nonempty
    with h | h
  · refine ⟨1, one_pos, fun y hy hy0 => ?_⟩
    by_contra hlt
    have : y ∈ (finite_inter_closedBall L 0 1).toFinset.filter (· ≠ 0) :=
      (hmem y).2 ⟨⟨(not_le.1 hlt).le, hy⟩, hy0⟩
    simp [h] at this
  · obtain ⟨y₀, hy₀, hmin⟩ := Finset.exists_min_image _ (fun y : E => ‖y‖) h
    have hy₀' := (hmem y₀).1 hy₀
    refine ⟨min 1 ‖y₀‖, lt_min one_pos (norm_pos_iff.2 hy₀'.2), fun y hy hy0 => ?_⟩
    by_cases hle : ‖y‖ ≤ 1
    · exact (min_le_right _ _).trans (hmin y ((hmem y).2 ⟨⟨hle, hy⟩, hy0⟩))
    · exact (min_le_left _ _).trans (not_le.1 hle).le

private lemma exists_sub_mem_voronoiCell (L : Submodule ℤ E) [DiscreteTopology L] (x : E) :
    ∃ y ∈ L, x - y ∈ voronoiCell L := by
  classical
  have hfin := finite_inter_closedBall L x ‖x‖
  have h0 : (0 : E) ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨by simp [Metric.mem_closedBall], L.zero_mem⟩
  obtain ⟨y, hy, hmin⟩ := hfin.toFinset.exists_min_image (fun y => ‖x - y‖) ⟨0, h0⟩
  rw [Set.Finite.mem_toFinset] at hy
  refine ⟨y, hy.2, mem_voronoiCell_iff_norm_le.2 fun z hz => ?_⟩
  rw [sub_sub]
  by_cases h : ‖x - (y + z)‖ ≤ ‖x‖
  · refine hmin (y + z) ?_
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, L.add_mem hy.2 hz⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact h
  · have := hmin 0 h0
    simp only [sub_zero] at this
    exact this.trans (not_le.1 h).le

private lemma exists_voronoiCell_subset_closedBall (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : ∃ R > 0, voronoiCell L ⊆ Metric.closedBall 0 R := by
  classical
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  let b := Module.Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ L
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ‖B.equivFunL.toContinuousLinearMap‖ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ norm_nonneg _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ i, C * (‖(b i : E)‖ ^ 2 / 2) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ Finset.sum_nonneg fun i _ => by positivity
  refine ⟨K + 1, by positivity, fun x hx => ?_⟩
  rw [mem_closedBall_zero_iff]
  have hxb : ∀ i, |⟪x, (b i : E)⟫| ≤ ‖(b i : E)‖ ^ 2 / 2 := by
    intro i
    rw [abs_le]
    have h1 := (mem_voronoiCell.1 hx) _ (b i).2
    have h2 := (mem_voronoiCell.1 hx) _ (L.neg_mem (b i).2)
    rw [inner_neg_right, norm_neg] at h2
    constructor <;> linarith
  have hc : ∀ i, |B.repr x i| ≤ C * ‖x‖ := by
    intro i
    have h1 := B.equivFunL.toContinuousLinearMap.le_opNorm x
    have h2 := norm_le_pi_norm (B.equivFunL x) i
    rw [← hC] at h1
    refine le_trans ?_ h1
    simpa [Real.norm_eq_abs] using h2
  have hsum : ⟪x, x⟫ = ∑ i, B.repr x i * ⟪x, (b i : E)⟫ := by
    calc ⟪x, x⟫ = ⟪x, ∑ i, B.repr x i • B i⟫ := by rw [B.sum_repr]
      _ = _ := by simp [inner_sum, real_inner_smul_right, B]
  have key : ‖x‖ ^ 2 ≤ ‖x‖ * K := by
    calc ‖x‖ ^ 2 = ∑ i, B.repr x i * ⟪x, (b i : E)⟫ := by
          rw [← hsum, real_inner_self_eq_norm_sq]
      _ ≤ ∑ i, (C * ‖x‖) * (‖(b i : E)‖ ^ 2 / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc _ ≤ |B.repr x i * ⟪x, (b i : E)⟫| := le_abs_self _
            _ = |B.repr x i| * |⟪x, (b i : E)⟫| := abs_mul _ _
            _ ≤ _ := mul_le_mul (hc i) (hxb i) (abs_nonneg _) (by positivity)
      _ = ‖x‖ * K := by
          rw [hK, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  nlinarith [norm_nonneg x]

/-- Radii attached to a full-rank lattice: a bound `R` on its Voronoi cell, a lower bound `r` on
its nonzero vectors, and the constant `ν = 20 R / r` of Claim 3.3. -/
private lemma exists_voronoi_data (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ R r ν : ℝ, 0 < r ∧ r ≤ R ∧ voronoiCell L ⊆ Metric.closedBall 0 R ∧
      (∀ y ∈ L, y ≠ 0 → r ≤ ‖y‖) ∧ ν = 20 * R / r := by
  obtain ⟨R, -, hR⟩ := exists_voronoiCell_subset_closedBall L
  obtain ⟨r, hr, hmin⟩ := exists_pos_le_norm L
  exact ⟨max R r, r, _, hr, le_max_right _ _,
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)), hmin, rfl⟩

private lemma injective_surjective_of_norm_sub_id_lt_one (A : E →L[ℝ] E)
    (hA : ‖A - ContinuousLinearMap.id ℝ E‖ < 1) :
    Function.Injective A ∧ Function.Surjective A := by
  have hinj : Function.Injective A := by
    intro x y hxy
    by_contra hne
    have h := norm_apply_sub_le A (x - y)
    rw [map_sub, hxy, sub_self, zero_sub, norm_neg] at h
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (A : E →ₗ[ℝ] E))).1 hinj⟩

private lemma det_id_add_smulRight (u v : E) (h : ⟪v, u⟫ = 0) :
    LinearMap.det (LinearMap.id +
      (((innerSL ℝ v).smulRight u : E →L[ℝ] E) : E →ₗ[ℝ] E)) = 1 := by
  let b := Module.finBasis ℝ E
  rw [← LinearMap.det_toMatrix b]
  have hT : LinearMap.toMatrix b b (((innerSL ℝ v).smulRight u : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      Matrix.replicateCol (Fin 1) (fun i => b.repr u i) *
        Matrix.replicateRow (Fin 1) (fun j => ⟪v, b j⟫) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.mul_apply, mul_comm]
  rw [map_add, LinearMap.toMatrix_id, hT]
  refine (Matrix.det_one_add_replicateCol_mul_replicateRow _ _).trans ?_
  have hs : ∑ j, ⟪v, b j⟫ * b.repr u j = ⟪v, u⟫ := by
    conv_rhs => rw [← b.sum_repr u]
    rw [inner_sum]
    simp [real_inner_smul_right, mul_comm]
  simp [dotProduct, hs, h]

private lemma integrableOn_of_subset_closedBall [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) {S : Set E} {ρ : ℝ}
    (hS : S ⊆ Metric.closedBall 0 ρ) : IntegrableOn f S volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set hS

/-! ### Claim 3.3 -/

private lemma voronoiCell_inclusions_aux (L : Submodule ℤ E) [DiscreteTopology L] {R r ν : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hR : voronoiCell L ⊆ Metric.closedBall 0 R)
    (hmin : ∀ y ∈ L, y ≠ 0 → r ≤ ‖y‖) (hν : ν = 20 * R / r) (A : E →L[ℝ] E)
    (hA : ‖A - ContinuousLinearMap.id ℝ E‖ < 1 / ν) :
    (1 - ν * ‖A - ContinuousLinearMap.id ℝ E‖) • voronoiCell L ⊆ A '' voronoiCell L ∧
    A '' voronoiCell L ⊆ (1 + ν * ‖A - ContinuousLinearMap.id ℝ E‖) • voronoiCell L ∧
    (1 - ν * ‖A - ContinuousLinearMap.id ℝ E‖) • voronoiCell L ⊆
      voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)) ∧
    voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)) ⊆
      (1 + ν * ‖A - ContinuousLinearMap.id ℝ E‖) • voronoiCell L := by
  obtain ⟨m, hm⟩ : ∃ m, m = ‖A - ContinuousLinearMap.id ℝ E‖ := ⟨_, rfl⟩
  rw [← hm] at hA ⊢
  have hR0 : 0 < R := hr.trans_le hrR
  have hν20 : 20 ≤ ν := by rw [hν, le_div_iff₀ hr]; linarith
  have hνpos : 0 < ν := by linarith
  have hm0 : 0 ≤ m := hm ▸ norm_nonneg _
  have hδ1 : ν * m < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hνpos).1 (by simpa using hA)
  have hδ0 : 0 ≤ ν * m := by positivity
  have hm20 : 20 * m ≤ ν * m := mul_le_mul_of_nonneg_right hν20 hm0
  have hRm : R * m * 20 = ν * m * r := by rw [hν]; field_simp
  have hm1 : m < 1 / 20 := by linarith
  have hball := closedBall_subset_voronoiCell hmin
  obtain ⟨hinj, hsurj⟩ := injective_surjective_of_norm_sub_id_lt_one A (by rw [← hm]; linarith)
  have hAx : ∀ x, ‖A x - x‖ ≤ m * ‖x‖ := fun x => hm ▸ norm_apply_sub_le A x
  have hVR : ∀ x ∈ voronoiCell L, ‖x‖ ≤ R := fun x hx => mem_closedBall_zero_iff.1 (hR hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `(1 - δ) V ⊆ A V`
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.1 hw
    obtain ⟨z, hz⟩ := hsurj ((1 - ν * m) • x)
    refine ⟨z, ?_, hz⟩
    have hz' : z = (1 - ν * m) • x + (z - A z) := by rw [hz]; abel
    rw [hz']
    refine sub_smul_add_mem_voronoiCell hball hx hδ0 hδ1.le ?_
    have h1 := hAx z
    have h2 : ‖A z‖ ≤ R := by
      rw [hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have := hVR x hx
      nlinarith [norm_nonneg x]
    have h3 := norm_sub_norm_le z (A z)
    rw [norm_sub_rev z (A z)] at h3
    have h4 := mul_le_mul_of_nonneg_right hm1.le (norm_nonneg z)
    have hz2 : ‖z‖ ≤ 2 * R := by linarith
    have h5 : m * ‖z‖ ≤ m * (2 * R) := mul_le_mul_of_nonneg_left hz2 hm0
    have h6 := mul_nonneg hR0.le hm0
    rw [norm_sub_rev]
    nlinarith
  · -- `A V ⊆ (1 + δ) V`
    rintro _ ⟨x, hx, rfl⟩
    have hpos : (0 : ℝ) < 1 + ν * m := by linarith
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne']
    have key : (1 + ν * m)⁻¹ • A x =
        (1 - ν * m / (1 + ν * m)) • x + (1 + ν * m)⁻¹ • (A x - x) := by
      rw [one_sub_div hpos.ne', add_sub_cancel_right, one_div, smul_sub]
      abel
    rw [key]
    refine sub_smul_add_mem_voronoiCell hball hx (by positivity) ?_ ?_
    · rw [div_le_one hpos]; linarith
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
      have h1 : ‖A x - x‖ ≤ ν * m * (r / 2) := by
        have := hAx x
        have := hVR x hx
        have := mul_le_mul_of_nonneg_left (hVR x hx) hm0
        nlinarith
      calc (1 + ν * m)⁻¹ * ‖A x - x‖ ≤ (1 + ν * m)⁻¹ * (ν * m * (r / 2)) := by gcongr
        _ = ν * m / (1 + ν * m) * (r / 2) := by ring
  · -- `(1 - δ) V ⊆ V(A L)`
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.1 hw
    rw [mem_voronoiCell]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hz
    simp only [LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe]
    rw [real_inner_smul_left]
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    have hN := hmin y hy hy0
    have hxy := (mem_voronoiCell.1 hx) y hy
    have hxR := hVR x hx
    have h1 : ⟪x, A y⟫ ≤ ‖y‖ ^ 2 / 2 + R * m * ‖y‖ := by
      have e : ⟪x, A y⟫ = ⟪x, y⟫ + ⟪x, A y - y⟫ := by rw [inner_sub_right]; ring
      have h2 : ⟪x, A y - y⟫ ≤ ‖x‖ * ‖A y - y‖ := real_inner_le_norm _ _
      have h3 : ‖x‖ * ‖A y - y‖ ≤ R * (m * ‖y‖) :=
        mul_le_mul hxR (hAx y) (norm_nonneg _) hR0.le
      linarith
    have h2 : (1 - m) * ‖y‖ ≤ ‖A y‖ := by
      have := norm_sub_norm_le y (A y)
      rw [norm_sub_rev] at this
      nlinarith [hAx y]
    have h3 : R * m * ‖y‖ ≤ ν * m / 20 * ‖y‖ ^ 2 := by
      have e : R * m = ν * m * r / 20 := by linarith
      rw [e]
      have := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ ν * m / 20 * ‖y‖)
      nlinarith
    have hc0 : 0 ≤ 1 - ν * m := by linarith
    have hAy2 : ((1 - m) * ‖y‖) ^ 2 ≤ ‖A y‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg y)) h2 2
    have hsc : (1 - ν * m) * (1 / 2 + ν * m / 20) ≤ (1 - m) ^ 2 / 2 := by
      nlinarith [sq_nonneg m, sq_nonneg (ν * m)]
    have hkey : (1 - ν * m) * (‖y‖ ^ 2 / 2 + ν * m / 20 * ‖y‖ ^ 2) ≤
        ((1 - m) * ‖y‖) ^ 2 / 2 := by
      calc _ = (1 - ν * m) * (1 / 2 + ν * m / 20) * ‖y‖ ^ 2 := by ring
        _ ≤ (1 - m) ^ 2 / 2 * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hsc (sq_nonneg _)
        _ = _ := by ring
    have hP : (1 - ν * m) * ⟪x, A y⟫ ≤ (1 - ν * m) * (‖y‖ ^ 2 / 2 + ν * m / 20 * ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    linarith
  · -- `V(A L) ⊆ (1 + δ) V`
    intro x hx
    have hpos : (0 : ℝ) < 1 + ν * m := by linarith
    have hxR : ‖x‖ ≤ (1 + m) * R := by
      obtain ⟨w, rfl⟩ := hsurj x
      obtain ⟨z, hz, hwz⟩ := exists_sub_mem_voronoiCell L w
      have hmem : A z ∈ L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ) :=
        Submodule.mem_map_of_mem hz
      have h1 := (mem_voronoiCell_iff_norm_le.1 hx) _ hmem
      rw [← map_sub] at h1
      have h2 := norm_sub_norm_le (A (w - z)) (w - z)
      have h3 := hAx (w - z)
      have h4 := hVR _ hwz
      have h5 := mul_le_mul_of_nonneg_left h4 hm0
      nlinarith
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne', mem_voronoiCell]
    intro y hy
    rw [real_inner_smul_left]
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    have hN := hmin y hy hy0
    have hmem : A y ∈ L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ) := Submodule.mem_map_of_mem hy
    have h1 := (mem_voronoiCell.1 hx) _ hmem
    have h2 : ‖A y‖ ≤ (1 + m) * ‖y‖ := by
      have := norm_sub_norm_le (A y) y
      linarith [hAx y]
    have h3 : ⟪x, y⟫ ≤ ⟪x, A y⟫ + ‖x‖ * ‖A y - y‖ := by
      have e : ⟪x, y⟫ = ⟪x, A y⟫ - ⟪x, A y - y⟫ := by rw [inner_sub_right]; ring
      have := abs_real_inner_le_norm x (A y - y)
      have := neg_abs_le ⟪x, A y - y⟫
      linarith
    have h4 : ‖x‖ * ‖A y - y‖ ≤ (1 + m) * R * (m * ‖y‖) :=
      mul_le_mul hxR (hAx y) (norm_nonneg _) (by positivity)
    have h5 : ‖A y‖ ^ 2 ≤ ((1 + m) * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [inv_mul_le_iff₀ hpos]
    have a1 : (1 + m) * R * (m * ‖y‖) ≤ 2 * (R * m) * ‖y‖ := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - m)
        (mul_nonneg (mul_nonneg hR0.le hm0) (norm_nonneg y))]
    have a2 := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ ν * m * ‖y‖ / 10)
    have h7 : (1 + m) ^ 2 + ν * m / 5 ≤ 1 + ν * m := by nlinarith
    have h8 : ((1 + m) * ‖y‖) ^ 2 / 2 + ν * m / 10 * ‖y‖ ^ 2 ≤ (1 + ν * m) * (‖y‖ ^ 2 / 2) := by
      calc _ = ((1 + m) ^ 2 + ν * m / 5) * (‖y‖ ^ 2 / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h7 (by positivity)
    nlinarith

/-- **Claim 3.3** (Regev–Stephens-Davidowitz). For a full-rank lattice `L` there is `ν > 1`
such that for every linear map `A` with `‖A - 1‖ < 1 / ν`,
`(1 - ν ‖A - 1‖) V(L) ⊆ A V(L) ⊆ (1 + ν ‖A - 1‖) V(L)` and
`(1 - ν ‖A - 1‖) V(L) ⊆ V(A L) ⊆ (1 + ν ‖A - 1‖) V(L)`. -/
theorem exists_voronoiCell_inclusions (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ ν : ℝ, 1 < ν ∧ ∀ A : E →L[ℝ] E, ‖A - ContinuousLinearMap.id ℝ E‖ < 1 / ν →
      (1 - ν * ‖A - ContinuousLinearMap.id ℝ E‖) • voronoiCell L ⊆ A '' voronoiCell L ∧
      A '' voronoiCell L ⊆ (1 + ν * ‖A - ContinuousLinearMap.id ℝ E‖) • voronoiCell L ∧
      (1 - ν * ‖A - ContinuousLinearMap.id ℝ E‖) • voronoiCell L ⊆
        voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)) ∧
      voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)) ⊆
        (1 + ν * ‖A - ContinuousLinearMap.id ℝ E‖) • voronoiCell L := by
  obtain ⟨R, r, ν, hr, hrR, hR, hmin, hν⟩ := exists_voronoi_data L
  refine ⟨ν, ?_, fun A hA => voronoiCell_inclusions_aux L hr hrR hR hmin hν A hA⟩
  rw [hν, lt_div_iff₀ hr]
  linarith

/-! ### Measure-theoretic facts -/

variable [MeasurableSpace E] [BorelSpace E]

private lemma volume_setOf_inner_eq (d : E) (hd : d ≠ 0) (c : ℝ) :
    volume {x : E | ⟪x, d⟫ = c} = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : E, p = (c / ‖d‖ ^ 2) • d := ⟨_, rfl⟩
  have hd2 : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd)
  have hK : (ℝ ∙ d)ᗮ ≠ ⊤ := by
    intro h
    have : d ∈ (ℝ ∙ d)ᗮ := h ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    exact hd (inner_self_eq_zero.1 this)
  have e1 : ∀ x : E, ⟪d, -p + x⟫ = ⟪x, d⟫ - c := by
    intro x
    rw [hp, inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ c hd2, real_inner_comm d x]
    ring
  have hsub : {x : E | ⟪x, d⟫ = c} = (fun x => -p + x) ⁻¹' ((ℝ ∙ d)ᗮ : Set E) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right, e1, sub_eq_zero]
  rw [hsub, measure_preimage_add]
  exact Measure.addHaar_submodule volume _ hK

/-- The Voronoi cell of a discrete `ℤ`-submodule is a fundamental domain of its translation
action. -/
private lemma isAddFundamentalDomain_voronoiCell (L : Submodule ℤ E) [DiscreteTopology L] :
    IsAddFundamentalDomain L (voronoiCell L) volume where
  nullMeasurableSet := (isClosed_voronoiCell L).measurableSet.nullMeasurableSet
  ae_covers := Filter.Eventually.of_forall fun x => by
    obtain ⟨y, hy, h⟩ := exists_sub_mem_voronoiCell L x
    refine ⟨⟨-y, L.neg_mem hy⟩, ?_⟩
    rw [sub_eq_neg_add] at h
    exact h
  aedisjoint := by
    intro g h hgh
    have hd : (g : E) - h ≠ 0 := sub_ne_zero.2 fun e => hgh (Subtype.ext e)
    refine measure_mono_null ?_ (volume_setOf_inner_eq ((g : E) - h) hd
      (‖(g : E) - h‖ ^ 2 / 2 + ⟪(h : E), (g : E) - h⟫))
    rintro x ⟨hxg, hxh⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem] at hxg hxh
    have hxg' : x - (g : E) ∈ voronoiCell L := by rw [sub_eq_neg_add]; exact hxg
    have hxh' : x - (h : E) ∈ voronoiCell L := by rw [sub_eq_neg_add]; exact hxh
    have h1 := (mem_voronoiCell.1 hxh') ((g : E) - h) (L.sub_mem g.2 h.2)
    have h2 := (mem_voronoiCell.1 hxg') ((h : E) - g) (L.sub_mem h.2 g.2)
    have hab := real_inner_comm (g : E) (h : E)
    simp only [Set.mem_ofPred_eq]
    simp only [inner_sub_left, inner_sub_right, norm_sub_sq_real, real_inner_self_eq_norm_sq]
      at h1 h2 ⊢
    linarith

private lemma measurePreserving_of_abs_det (A : E →L[ℝ] E)
    (hA : |LinearMap.det (A : E →ₗ[ℝ] E)| = 1) : MeasurePreserving A volume volume := by
  refine ⟨A.continuous.measurable, ?_⟩
  have hdet : LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 := by
    intro h
    rw [h, abs_zero] at hA
    exact zero_ne_one hA
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure E)) hdet
  rw [abs_inv, hA, inv_one, ENNReal.ofReal_one, one_smul] at this
  exact this

private lemma gaussMass_image_eq (A : E →L[ℝ] E) (hA : |LinearMap.det (A : E →ₗ[ℝ] E)| = 1)
    (e : E ≃L[ℝ] E) (he : ∀ x, e x = A x) (s : ℝ) (S : Set E) :
    gaussMass s (A '' S) = ∫ x in S, (s ^ finrank ℝ E)⁻¹ * gaussWeight s (A x) := by
  have hfun : (e.toHomeomorph : E → E) = A := funext he
  have hemb : MeasurableEmbedding (A : E → E) := by
    rw [← hfun]
    exact e.toHomeomorph.measurableEmbedding
  exact (measurePreserving_of_abs_det A hA).setIntegral_image_emb hemb _ S

private lemma measureReal_smul_voronoiCell (L : Submodule ℤ E) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (t • voronoiCell L) = t ^ finrank ℝ E * volume.real (voronoiCell L) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_smul_of_nonneg volume ht,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht _)]

private lemma measureReal_shell_le (L : Submodule ℤ E) (hVfin : volume (voronoiCell L) ≠ ⊤)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    volume.real ((1 + δ) • voronoiCell L \ (1 - δ) • voronoiCell L) ≤
      finrank ℝ E * 2 ^ finrank ℝ E * δ * volume.real (voronoiCell L) := by
  have hsub : (1 - δ) • voronoiCell L ⊆ (1 + δ) • voronoiCell L :=
    smul_voronoiCell_subset (by linarith) (by linarith)
  have hfin : volume ((1 + δ) • voronoiCell L) ≠ ⊤ := by
    rw [Measure.addHaar_smul_of_nonneg volume (by linarith)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin
  rw [measureReal_sdiff hsub ((isClosed_voronoiCell L).smul₀ _).measurableSet hfin,
    measureReal_smul_voronoiCell L (by linarith), measureReal_smul_voronoiCell L (by linarith),
    ← sub_mul]
  exact mul_le_mul_of_nonneg_right (one_add_pow_sub_one_sub_pow_le _ h0 h1) measureReal_nonneg

private lemma setIntegral_sub_setIntegral_le {f : E → ℝ} {c : ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfc : ∀ x, f x ≤ c) {S X T : Set E} (hfi : IntegrableOn f T volume)
    (hX : MeasurableSet X) (hSX : S ⊆ X) (hXT : X ⊆ T) (hT : volume T ≠ ⊤) :
    0 ≤ (∫ x in T, f x) - ∫ x in X, f x ∧
      (∫ x in T, f x) - ∫ x in X, f x ≤ c * volume.real (T \ S) := by
  have hsd : ∫ x in T \ X, f x = (∫ x in T, f x) - ∫ x in X, f x :=
    setIntegral_sdiff hX hfi hXT
  rw [← hsd]
  have hTX : volume (T \ X) ≠ ⊤ := measure_ne_top_of_subset Set.sdiff_subset hT
  have hc : 0 ≤ c := (hf0 0).trans (hfc 0)
  refine ⟨integral_nonneg fun x => hf0 x, ?_⟩
  calc ∫ x in T \ X, f x ≤ ∫ _ in T \ X, c :=
        integral_mono (hfi.mono_set Set.sdiff_subset) (integrableOn_const hTX) fun x => hfc x
    _ = volume.real (T \ X) * c := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ volume.real (T \ S) * c :=
        mul_le_mul_of_nonneg_right (measureReal_mono (Set.sdiff_subset_sdiff_right hSX)
          (measure_ne_top_of_subset Set.sdiff_subset hT)) hc
    _ = c * volume.real (T \ S) := mul_comm _ _

/-! ### Continuity at the identity -/

/-- The Gaussian mass of the Voronoi cell of `A L` is continuous in `A` at `A = 1` (a
consequence of Claim 3.3). -/
theorem continuousAt_gaussMass_voronoiCell_map (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {s : ℝ} (hs : 0 < s) :
    ContinuousAt (fun A : E →L[ℝ] E =>
      gaussMass s (voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ))))
      (ContinuousLinearMap.id ℝ E) := by
  obtain ⟨R, r, ν, hr, hrR, hR, hmin, hν⟩ := exists_voronoi_data L
  have hR0 : 0 < R := hr.trans_le hrR
  have hν20 : 20 ≤ ν := by rw [hν, le_div_iff₀ hr]; linarith
  have hν0 : 0 < ν := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (s ^ finrank ℝ E)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hg : ∀ X : Set E, gaussMass s X = ∫ x in X, c * gaussWeight s x := by
    intro X; rw [hc]; rfl
  have hVfin : volume (voronoiCell L) ≠ ⊤ :=
    measure_ne_top_of_subset hR (isCompact_closedBall _ _).measure_lt_top.ne
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = c * (finrank ℝ E * 2 ^ finrank ℝ E * ν *
      volume.real (voronoiCell L)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    have := measureReal_nonneg (μ := volume) (s := voronoiCell L)
    positivity
  have hid : L.map (((ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E).restrictScalars ℤ) =
      L := by
    ext x
    simp
  have hf0 : ∀ x : E, 0 ≤ c * gaussWeight s x := fun x => mul_nonneg hc0 (gaussWeight_pos s x).le
  have hfc : ∀ x : E, c * gaussWeight s x ≤ c :=
    fun x => mul_le_of_le_one_right hc0 (gaussWeight_le_one s x)
  have hbound : ∀ A : E →L[ℝ] E, ‖A - ContinuousLinearMap.id ℝ E‖ < 1 / ν →
      |gaussMass s (voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ))) -
        gaussMass s (voronoiCell (L.map
          (((ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E).restrictScalars ℤ)))| ≤
        K * ‖A - ContinuousLinearMap.id ℝ E‖ := by
    intro A hA
    rw [hid]
    obtain ⟨-, -, h2a, h2b⟩ := voronoiCell_inclusions_aux L hr hrR hR hmin hν A hA
    obtain ⟨m, hm⟩ : ∃ m, m = ‖A - ContinuousLinearMap.id ℝ E‖ := ⟨_, rfl⟩
    rw [← hm] at h2a h2b hA ⊢
    have hm0 : 0 ≤ m := hm ▸ norm_nonneg _
    have hδ0 : 0 ≤ ν * m := by positivity
    have hδ1 : ν * m ≤ 1 := by
      rw [mul_comm]; exact ((lt_div_iff₀ hν0).1 (by simpa using hA)).le
    have hTb : (1 + ν * m) • voronoiCell L ⊆ Metric.closedBall 0 (2 * R) :=
      smul_subset_closedBall hR (by positivity) (by linarith) hR0.le
    have hTfin : volume ((1 + ν * m) • voronoiCell L) ≠ ⊤ :=
      measure_ne_top_of_subset hTb (isCompact_closedBall _ _).measure_lt_top.ne
    have hfi : IntegrableOn (fun x => c * gaussWeight s x) ((1 + ν * m) • voronoiCell L) volume :=
      integrableOn_of_subset_closedBall (continuous_const.mul (continuous_gaussWeight s)) hTb
    have hVS : (1 - ν * m) • voronoiCell L ⊆ voronoiCell L := by
      simpa using smul_voronoiCell_subset (L := L) (a := 1 - ν * m) (b := 1) (by linarith)
        (by linarith)
    have hVT : voronoiCell L ⊆ (1 + ν * m) • voronoiCell L := by
      simpa using smul_voronoiCell_subset (L := L) (a := 1) (b := 1 + ν * m) (by linarith)
        (by linarith)
    obtain ⟨a1, a2⟩ := setIntegral_sub_setIntegral_le hf0 hfc hfi
      (isClosed_voronoiCell _).measurableSet h2a h2b hTfin
    obtain ⟨b1, b2⟩ := setIntegral_sub_setIntegral_le hf0 hfc hfi
      (isClosed_voronoiCell L).measurableSet hVS hVT hTfin
    have hshell := mul_le_mul_of_nonneg_left (measureReal_shell_le L hVfin hδ0 hδ1) hc0
    have e : K * m = c * (finrank ℝ E * 2 ^ finrank ℝ E * (ν * m) *
        volume.real (voronoiCell L)) := by rw [hK]; ring
    rw [hg, hg, abs_le]
    constructor <;> linarith
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (1 / ν) (ε / (K + 1)), by positivity, fun A hA => ?_⟩
  rw [dist_eq_norm] at hA
  have hA1 : ‖A - ContinuousLinearMap.id ℝ E‖ < 1 / ν := hA.trans_le (min_le_left _ _)
  have hA2 : ‖A - ContinuousLinearMap.id ℝ E‖ < ε / (K + 1) := hA.trans_le (min_le_right _ _)
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (hbound A hA1) ?_
  have hK1 : 0 < K + 1 := by linarith
  calc K * ‖A - ContinuousLinearMap.id ℝ E‖ ≤ (K + 1) * ‖A - ContinuousLinearMap.id ℝ E‖ := by
        nlinarith [norm_nonneg (A - ContinuousLinearMap.id ℝ E)]
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hA2 hK1
    _ = ε := by field_simp

/-! ### The second-order comparison of `V(A L)` and `A V(L)` -/

/-- For determinant-one maps `A` near the identity, the Gaussian mass of the Voronoi cell of
`A L` exceeds that of the image `A V(L)` by at most `C ‖A - 1‖²` (proof of Theorem 3.1). -/
theorem gaussMass_voronoiCell_map_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {s : ℝ} (hs : 0 < s) :
    ∃ C m₀ : ℝ, 0 < m₀ ∧ ∀ A : E →L[ℝ] E, ‖A - ContinuousLinearMap.id ℝ E‖ < m₀ →
      |LinearMap.det (A : E →ₗ[ℝ] E)| = 1 →
      gaussMass s (voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ))) ≤
        gaussMass s (A '' voronoiCell L) + C * ‖A - ContinuousLinearMap.id ℝ E‖ ^ 2 := by
  obtain ⟨R, r, ν, hr, hrR, hR, hmin, hν⟩ := exists_voronoi_data L
  have hR0 : 0 < R := hr.trans_le hrR
  have hν20 : 20 ≤ ν := by rw [hν, le_div_iff₀ hr]; linarith
  have hν0 : 0 < ν := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (s ^ finrank ℝ E)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hg : ∀ X : Set E, gaussMass s X = ∫ x in X, c * gaussWeight s x := by
    intro X; rw [hc]; rfl
  have hVc : IsCompact (voronoiCell L) := Metric.isCompact_of_isClosed_isBounded
    (isClosed_voronoiCell L) (Metric.isBounded_closedBall.subset hR)
  have hVfin : volume (voronoiCell L) ≠ ⊤ := hVc.measure_lt_top.ne
  have hps : 0 ≤ π / s ^ 2 := by positivity
  refine ⟨c * (π / s ^ 2) * (8 * R ^ 2) * (finrank ℝ E * 2 ^ finrank ℝ E * ν *
    volume.real (voronoiCell L)), 1 / ν, by positivity, fun A hA hdetA => ?_⟩
  obtain ⟨h1b, h1a, h2a, h2b⟩ := voronoiCell_inclusions_aux L hr hrR hR hmin hν A hA
  obtain ⟨m, hm⟩ : ∃ m, m = ‖A - ContinuousLinearMap.id ℝ E‖ := ⟨_, rfl⟩
  rw [← hm] at h1b h1a h2a h2b hA ⊢
  have hm0 : 0 ≤ m := hm ▸ norm_nonneg _
  have hδ0 : 0 ≤ ν * m := by positivity
  have hδ1 : ν * m < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hν0).1 (by simpa using hA)
  have hm20 : 20 * m ≤ ν * m := mul_le_mul_of_nonneg_right hν20 hm0
  have hm1 : m < 1 / 20 := by linarith
  have hAx : ∀ x, ‖A x - x‖ ≤ m * ‖x‖ := fun x => hm ▸ norm_apply_sub_le A x
  have hVR : ∀ x ∈ voronoiCell L, ‖x‖ ≤ R := fun x hx => mem_closedBall_zero_iff.1 (hR hx)
  obtain ⟨hinj, hsurj⟩ := injective_surjective_of_norm_sub_id_lt_one A (by rw [← hm]; linarith)
  -- the image lattice and the linear equivalence `e = A`
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (A : E →ₗ[ℝ] E) ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have he : ∀ x, e x = A x := fun x => rfl
  have hALeq : L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ) =
      ZLattice.comap ℝ L e.symm.toLinearMap := by
    ext x
    rw [Submodule.mem_map]
    change _ ↔ e.symm x ∈ L
    constructor
    · rintro ⟨y, hy, rfl⟩
      change e.symm (e y) ∈ L
      rw [e.symm_apply_apply]
      exact hy
    · intro hx
      refine ⟨e.symm x, hx, ?_⟩
      change e (e.symm x) = x
      exact e.apply_symm_apply x
  obtain ⟨hAd, hAz⟩ : ∃ _ : DiscreteTopology (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)),
      IsZLattice ℝ (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)) := by
    rw [hALeq]
    exact ⟨inferInstance, inferInstance⟩
  have : MeasurableVAdd (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)) E :=
    (inferInstance : MeasurableVAdd (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)).toAddSubgroup E)
  have : VAddInvariantMeasure (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)) E volume :=
    (inferInstance : VAddInvariantMeasure
      (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)).toAddSubgroup E volume)
  -- `A V(L)` is a fundamental domain of `A L`
  let eM : E ≃ᵐ E := e.toHomeomorph.toMeasurableEquiv
  have hmpM : MeasurePreserving eM volume volume := measurePreserving_of_abs_det A hdetA
  have hsymm : MeasurePreserving eM.symm volume volume := MeasurePreserving.symm eM hmpM
  let eG : ↥(L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)) ≃ ↥L :=
    { toFun := fun g => ⟨e.symm g, by
        obtain ⟨y, hy, hy'⟩ := Submodule.mem_map.1 g.2
        rw [← hy']
        change e.symm (e y) ∈ L
        rw [e.symm_apply_apply]
        exact hy⟩
      invFun := fun g => ⟨A g, Submodule.mem_map_of_mem g.2⟩
      left_inv := fun g => Subtype.ext (e.apply_symm_apply (g : E))
      right_inv := fun g => Subtype.ext (e.symm_apply_apply (g : E)) }
  have hFD2 : IsAddFundamentalDomain (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ))
      (A '' voronoiCell L) volume := by
    have := (isAddFundamentalDomain_voronoiCell L).image_of_equiv eM.toEquiv
      hsymm.quasiMeasurePreserving eG (fun g x => by
        change e ((e.symm (g : E)) + x) = (g : E) + e x
        rw [map_add, e.apply_symm_apply])
    exact this
  have hFD1 := isAddFundamentalDomain_voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ))
  -- the periodic comparison function
  obtain ⟨F, hF⟩ : ∃ F : E → ℝ, F = fun x => c * rexp (-π * Metric.infDist x
      (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ) : Set E) ^ 2 / s ^ 2) := ⟨_, rfl⟩
  have hFcont : Continuous F := by
    rw [hF]
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul ((Metric.continuous_infDist_pt _).pow 2)).div_const _))
  have hper : ∀ (g : ↥(L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ))) (x : E),
      F (g +ᵥ x) = F x := by
    intro g x
    rw [hF]
    change c * rexp (-π * Metric.infDist ((g : E) + x) _ ^ 2 / s ^ 2) = _
    rw [infDist_add_eq _ g.2 x]
  have hAVsub : A '' voronoiCell L ⊆ Metric.closedBall 0 (2 * R) :=
    h1a.trans (smul_subset_closedBall hR (by positivity) (by linarith) hR0.le)
  have hAVmeas : MeasurableSet (A '' voronoiCell L) :=
    (hVc.image A.continuous).isClosed.measurableSet
  have hFi : IntegrableOn F (A '' voronoiCell L) volume :=
    integrableOn_of_subset_closedBall hFcont hAVsub
  have hwi : IntegrableOn (fun x => c * gaussWeight s x) (A '' voronoiCell L) volume :=
    integrableOn_of_subset_closedBall (continuous_const.mul (continuous_gaussWeight s)) hAVsub
  have hgF : gaussMass s (voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ))) =
      ∫ x in voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)), F x := by
    rw [hg]
    refine setIntegral_congr_fun (isClosed_voronoiCell _).measurableSet fun x hx => ?_
    simp only [hF, gaussWeight, infDist_eq_norm_of_mem_voronoiCell hx]
  have hFD : ∫ x in voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)), F x =
      ∫ x in A '' voronoiCell L, F x := hFD1.setIntegral_eq hFD2 hper
  -- the pointwise bound
  have hpt : ∀ x ∈ A '' voronoiCell L \ voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)),
      F x - c * gaussWeight s x ≤ c * (π / s ^ 2 * (8 * m * R ^ 2)) := by
    rintro _ ⟨⟨v, hv, rfl⟩, -⟩
    obtain ⟨d, hd⟩ : ∃ d, d = Metric.infDist (A v)
        (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ) : Set E) := ⟨_, rfl⟩
    have hd0 : 0 ≤ d := hd ▸ Metric.infDist_nonneg
    have hvR := hVR v hv
    have hd_le : d ≤ ‖A v‖ := by
      rw [hd]
      simpa using Metric.infDist_le_dist_of_mem (x := A v)
        ((Submodule.zero_mem _ : (0 : E) ∈ L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)))
    have hd_ge : (1 - m) * ‖v‖ ≤ d := by
      rw [hd, Metric.le_infDist ⟨0, Submodule.zero_mem _⟩]
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hz
      change (1 - m) * ‖v‖ ≤ dist (A v) (A y)
      rw [dist_eq_norm, ← map_sub]
      have h1 := norm_sub_norm_le (v - y) (A (v - y))
      rw [norm_sub_rev (v - y) (A (v - y))] at h1
      have h2 := hAx (v - y)
      have h3 := mem_voronoiCell_iff_norm_le.1 hv y hy
      have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 - m)
      nlinarith
    have hx_le : ‖A v‖ ≤ (1 + m) * ‖v‖ := by
      have := norm_sub_norm_le (A v) v
      linarith [hAx v]
    have e1 : ‖A v‖ - d ≤ 2 * m * R := by
      have := mul_le_mul_of_nonneg_left hvR hm0
      nlinarith
    have e2 : ‖A v‖ + d ≤ 4 * R := by
      have : (1 + m) * ‖v‖ ≤ 2 * R := by nlinarith [norm_nonneg v]
      linarith
    have e3 : ‖A v‖ ^ 2 - d ^ 2 ≤ 8 * m * R ^ 2 := by
      have := mul_le_mul e1 e2 (by linarith) (by positivity)
      nlinarith
    have eneg : ∀ t : ℝ, -π * t / s ^ 2 = -(π / s ^ 2 * t) := fun t => by ring
    have hu0 : -π * d ^ 2 / s ^ 2 ≤ 0 := by
      rw [eneg]; have := mul_nonneg hps (sq_nonneg d); linarith
    have hwu : -π * ‖A v‖ ^ 2 / s ^ 2 ≤ -π * d ^ 2 / s ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd_le 2) hps
      rw [eneg, eneg]; linarith
    have hexp := exp_sub_exp_le hu0 hwu
    have hdiff : -π * d ^ 2 / s ^ 2 - -π * ‖A v‖ ^ 2 / s ^ 2 =
        π / s ^ 2 * (‖A v‖ ^ 2 - d ^ 2) := by ring
    calc F (A v) - c * gaussWeight s (A v) =
          c * (rexp (-π * d ^ 2 / s ^ 2) - rexp (-π * ‖A v‖ ^ 2 / s ^ 2)) := by
          rw [hF, hd]; simp only [gaussWeight]; ring
      _ ≤ c * (π / s ^ 2 * (8 * m * R ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hc0
          calc _ ≤ _ := hexp
            _ = π / s ^ 2 * (‖A v‖ ^ 2 - d ^ 2) := hdiff
            _ ≤ _ := mul_le_mul_of_nonneg_left e3 hps
  -- integrate the bound
  have hdiffmeas : MeasurableSet
      (A '' voronoiCell L \ voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ))) :=
    hAVmeas.diff (isClosed_voronoiCell _).measurableSet
  have hdiffsub : A '' voronoiCell L \ voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)) ⊆
      (1 + ν * m) • voronoiCell L \ (1 - ν * m) • voronoiCell L :=
    fun x hx => ⟨h1a hx.1, fun h => hx.2 (h2a h)⟩
  have hshellfin : volume ((1 + ν * m) • voronoiCell L \ (1 - ν * m) • voronoiCell L) ≠ ⊤ :=
    measure_ne_top_of_subset (Set.sdiff_subset.trans
      (smul_subset_closedBall hR (by positivity) (by linarith) hR0.le))
      (isCompact_closedBall _ _).measure_lt_top.ne
  have hdiffle := measureReal_mono hdiffsub hshellfin
  have hshell := measureReal_shell_le L hVfin hδ0 hδ1.le
  have hI1 : ∫ x in A '' voronoiCell L, (F x - c * gaussWeight s x) =
      ∫ x in A '' voronoiCell L \ voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)),
        (F x - c * gaussWeight s x) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hAVmeas Set.sdiff_subset ?_
    intro x hx
    have hxV : x ∈ voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)) := by
      by_contra h
      exact hx.2 ⟨hx.1, h⟩
    rw [hF]
    simp only [gaussWeight, infDist_eq_norm_of_mem_voronoiCell hxV, sub_self]
  have hK'0 : 0 ≤ c * (π / s ^ 2 * (8 * m * R ^ 2)) := by positivity
  have hI2 : ∫ x in A '' voronoiCell L \ voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)),
      (F x - c * gaussWeight s x) ≤
      volume.real (A '' voronoiCell L \ voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)))
        * (c * (π / s ^ 2 * (8 * m * R ^ 2))) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on ((hFi.sub hwi).mono_set Set.sdiff_subset)
      (integrableOn_const (measure_ne_top_of_subset hdiffsub hshellfin)) hdiffmeas hpt
  have hsub : ∫ x in A '' voronoiCell L, (F x - c * gaussWeight s x) =
      (∫ x in A '' voronoiCell L, F x) - ∫ x in A '' voronoiCell L, c * gaussWeight s x :=
    integral_sub hFi hwi
  have hprod := mul_le_mul_of_nonneg_right (hdiffle.trans hshell) hK'0
  rw [hgF, hFD, hg]
  have e : c * (π / s ^ 2) * (8 * R ^ 2) * (finrank ℝ E * 2 ^ finrank ℝ E * ν *
      volume.real (voronoiCell L)) * m ^ 2 = finrank ℝ E * 2 ^ finrank ℝ E * (ν * m) *
      volume.real (voronoiCell L) * (c * (π / s ^ 2 * (8 * m * R ^ 2))) := by ring
  linarith

/-! ### The derivative along shears -/

/-- At a local minimum of the Voronoi mass over determinant-one maps, the Gaussian second-moment
form of the Voronoi cell vanishes on orthogonal pairs. -/
private lemma setIntegral_gaussWeight_inner_mul_inner_eq_zero (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {s : ℝ} (hs : 0 < s)
    (hmin : ∀ᶠ A : E →L[ℝ] E in 𝓝 (ContinuousLinearMap.id ℝ E),
      LinearMap.det (A : E →ₗ[ℝ] E) = 1 →
        gaussMass s (voronoiCell L) ≤
          gaussMass s (voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ))))
    (u v : E) (huv : ⟪v, u⟫ = 0) :
    ∫ x in voronoiCell L, gaussWeight s x * (⟪x, u⟫ * ⟪x, v⟫) = 0 := by
  obtain ⟨R, r, ν, hr, hrR, hR, -, -⟩ := exists_voronoi_data L
  obtain ⟨C, m₀, hm₀, hest⟩ := gaussMass_voronoiCell_map_le L hs
  have hVc : IsCompact (voronoiCell L) := Metric.isCompact_of_isClosed_isBounded
    (isClosed_voronoiCell L) (Metric.isBounded_closedBall.subset hR)
  have hVmeas : MeasurableSet (voronoiCell L) := (isClosed_voronoiCell L).measurableSet
  have hVfin : volume (voronoiCell L) ≠ ⊤ := hVc.measure_lt_top.ne
  obtain ⟨T, hTdef⟩ : ∃ T : E →L[ℝ] E, T = (innerSL ℝ v).smulRight u := ⟨_, rfl⟩
  have hT : ∀ x, T x = ⟪v, x⟫ • u := fun x => by
    rw [hTdef, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  obtain ⟨A, hA⟩ : ∃ A : ℝ → E →L[ℝ] E, A = fun ε => ContinuousLinearMap.id ℝ E + ε • T :=
    ⟨_, rfl⟩
  have hAapp : ∀ ε x, A ε x = x + (ε * ⟪v, x⟫) • u := by
    intro ε x
    rw [hA]
    simp only [_root_.add_apply, ContinuousLinearMap.id_apply,
      _root_.smul_apply, hT, smul_smul]
  have hdet : ∀ ε, LinearMap.det ((A ε : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 := by
    intro ε
    have : ((A ε : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        LinearMap.id + (((innerSL ℝ v).smulRight (ε • u) : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      ext x
      simp only [LinearMap.add_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hAapp]
      congr 1
      rw [smul_smul, mul_comm]
    rw [this]
    exact det_id_add_smulRight (ε • u) v (by rw [real_inner_smul_right, huv, mul_zero])
  have hinv1 : ∀ ε, Function.LeftInverse ⇑(ContinuousLinearMap.id ℝ E - ε • T) ⇑(A ε) := by
    intro ε x
    rw [_root_.sub_apply, ContinuousLinearMap.id_apply,
      _root_.smul_apply, hT, hAapp, inner_add_right, real_inner_smul_right, huv,
      mul_zero, add_zero, smul_smul]
    abel
  have hinv2 : ∀ ε, Function.RightInverse ⇑(ContinuousLinearMap.id ℝ E - ε • T) ⇑(A ε) := by
    intro ε x
    rw [hAapp]
    simp only [_root_.sub_apply, ContinuousLinearMap.id_apply,
      _root_.smul_apply, hT, inner_sub_right, real_inner_smul_right, huv,
      mul_zero, sub_zero, smul_smul]
    abel
  let e : ℝ → E ≃L[ℝ] E := fun ε =>
    ContinuousLinearEquiv.equivOfInverse (A ε) (ContinuousLinearMap.id ℝ E - ε • T)
      (hinv1 ε) (hinv2 ε)
  have hAcont : Continuous A := by
    rw [hA]; exact continuous_const.add (continuous_id.smul continuous_const)
  have hA0 : A 0 = ContinuousLinearMap.id ℝ E := by rw [hA]; simp
  have htend : Tendsto A (𝓝 0) (𝓝 (ContinuousLinearMap.id ℝ E)) := hA0 ▸ hAcont.tendsto 0
  have hnorm : ∀ ε, ‖A ε - ContinuousLinearMap.id ℝ E‖ = |ε| * ‖T‖ := by
    intro ε; rw [hA]; simp [norm_smul]
  have hev1 := htend.eventually hmin
  have hev2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖A ε - ContinuousLinearMap.id ℝ E‖ < m₀ :=
    (htend.eventually (Metric.ball_mem_nhds _ hm₀)).mono fun ε h => by
      rwa [dist_eq_norm] at h
  have hpt : ∀ ε x, (s ^ finrank ℝ E)⁻¹ * gaussWeight s (A ε x) = shearIntegrand s u v x ε := by
    intro ε x
    have h2 : ‖x + (ε * ⟪v, x⟫) • u‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * (ε * ⟪v, x⟫) * ⟪x, u⟫ + (ε * ⟪v, x⟫) ^ 2 * ‖u‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hAapp, shearIntegrand, gaussWeight, h2]
    congr 2
    ring
  have hφ : ∀ ε, ∫ x in voronoiCell L, (s ^ finrank ℝ E)⁻¹ * gaussWeight s (A ε x) =
      ∫ x in voronoiCell L, shearIntegrand s u v x ε := fun ε => by simp only [hpt]
  have h00 : ∫ x in voronoiCell L, shearIntegrand s u v x 0 = gaussMass s (voronoiCell L) := by
    simp only [shearIntegrand_zero]
    rfl
  have hloc : IsLocalMin (fun ε : ℝ => (∫ x in voronoiCell L, shearIntegrand s u v x ε) +
      C * ‖T‖ ^ 2 * ε ^ 2) 0 := by
    refine Filter.Eventually.mono (hev1.and hev2) fun ε ⟨h1, h2⟩ => ?_
    change (∫ x in voronoiCell L, shearIntegrand s u v x 0) + C * ‖T‖ ^ 2 * 0 ^ 2 ≤
      (∫ x in voronoiCell L, shearIntegrand s u v x ε) + C * ‖T‖ ^ 2 * ε ^ 2
    have hgA := h1 (hdet ε)
    have hestA := hest (A ε) h2 (by rw [hdet ε, abs_one])
    rw [gaussMass_image_eq (A ε) (by rw [hdet ε, abs_one]) (e ε) (fun x => rfl) s, hnorm ε,
      hφ ε] at hestA
    have hsq : (|ε| * ‖T‖) ^ 2 = ‖T‖ ^ 2 * ε ^ 2 := by rw [mul_pow, sq_abs]; ring
    rw [hsq] at hestA
    rw [h00]
    nlinarith
  -- differentiate under the integral
  obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod hVc).exists_bound_of_continuousOn
    (continuous_shearIntegrandDeriv s u v).continuousOn
  have hcontF : ∀ ε, Continuous fun x => shearIntegrand s u v x ε := fun ε =>
    (continuous_shearIntegrand s u v).comp (continuous_const.prodMk continuous_id)
  have hcontF' : ∀ ε, Continuous fun x => shearIntegrandDeriv s u v x ε := fun ε =>
    (continuous_shearIntegrandDeriv s u v).comp (continuous_const.prodMk continuous_id)
  obtain ⟨-, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (voronoiCell L)) (x₀ := (0 : ℝ))
    (F := fun ε x => shearIntegrand s u v x ε) (F' := fun ε x => shearIntegrandDeriv s u v x ε)
    (bound := fun _ => K) (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Filter.Eventually.of_forall fun ε => (hcontF ε).aestronglyMeasurable)
    ((hcontF 0).continuousOn.integrableOn_compact hVc)
    (hcontF' 0).aestronglyMeasurable
    ((ae_restrict_iff' hVmeas).2 (Filter.Eventually.of_forall fun x hx ε hε =>
      hK (ε, x) ⟨Metric.ball_subset_closedBall hε, hx⟩))
    (integrableOn_const hVfin)
    (Filter.Eventually.of_forall fun x ε _ => hasDerivAt_shearIntegrand s u v x ε)
  have h0 := hloc.hasDerivAt_eq_zero (hderiv.add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul
    (C * ‖T‖ ^ 2)))
  simp only [shearIntegrandDeriv_zero, integral_const_mul] at h0
  have hcoef : -2 * π * (s ^ finrank ℝ E)⁻¹ / s ^ 2 ≠ 0 := by
    have : 0 < 2 * π * (s ^ finrank ℝ E)⁻¹ / s ^ 2 := by positivity
    intro h
    have e : -2 * π * (s ^ finrank ℝ E)⁻¹ / s ^ 2 = -(2 * π * (s ^ finrank ℝ E)⁻¹ / s ^ 2) := by
      ring
    linarith
  have h0' : -2 * π * (s ^ finrank ℝ E)⁻¹ / s ^ 2 *
      ∫ x in voronoiCell L, gaussWeight s x * (⟪x, u⟫ * ⟪x, v⟫) = 0 := by
    simpa using h0
  exact (mul_eq_zero.1 h0').resolve_left hcoef

/-! ### Isotropy -/

private lemma isGaussIsotropic_of_forall_orthogonal (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (s : ℝ)
    (horth : ∀ u v : E, ⟪v, u⟫ = 0 →
      ∫ x in voronoiCell L, gaussWeight s x * (⟪x, u⟫ * ⟪x, v⟫) = 0) :
    IsGaussIsotropic s (voronoiCell L) := by
  obtain ⟨R, r, ν, hr, hrR, hR, hmin, -⟩ := exists_voronoi_data L
  obtain ⟨B, hB⟩ : ∃ B : E → E → ℝ, ∀ u v,
      B u v = ∫ x in voronoiCell L, gaussWeight s x * (⟪x, u⟫ * ⟪x, v⟫) :=
    ⟨fun u v => _, fun _ _ => rfl⟩
  have hint : ∀ u v : E, IntegrableOn (fun x => gaussWeight s x * (⟪x, u⟫ * ⟪x, v⟫))
      (voronoiCell L) volume := fun u v =>
    integrableOn_of_subset_closedBall ((continuous_gaussWeight s).mul
      ((continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const))) hR
  by_cases hE : ∃ e : E, ‖e‖ = 1
  swap
  · have h0 : ∀ x : E, x = 0 := by
      intro x
      by_contra hx
      exact hE ⟨‖x‖⁻¹ • x, by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩
    refine ⟨1, one_pos, fun u v => ?_⟩
    simp [h0 u]
  obtain ⟨e, he⟩ := hE
  have hunit : ∀ u₁ : E, ‖u₁‖ = 1 → B u₁ u₁ = B e e := by
    intro u₁ hu₁
    have h := horth (u₁ + e) (u₁ - e) (by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hu₁, he, real_inner_comm u₁ e]
      ring)
    have hsub2 : ∫ x in voronoiCell L, (gaussWeight s x * (⟪x, u₁⟫ * ⟪x, u₁⟫) -
        gaussWeight s x * (⟪x, e⟫ * ⟪x, e⟫)) = B u₁ u₁ - B e e := by
      rw [hB, hB]
      exact integral_sub (hint _ _) (hint _ _)
    have h2 : ∫ x in voronoiCell L, gaussWeight s x * (⟪x, u₁ + e⟫ * ⟪x, u₁ - e⟫) =
        B u₁ u₁ - B e e := by
      rw [← hsub2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [inner_add_right, inner_sub_right]
      ring
    linarith
  have hproj : ∀ u v : E, u ≠ 0 → B u v = ⟪u, v⟫ / ‖u‖ ^ 2 * B u u := by
    intro u v hu
    have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
    have h := horth u (v - (⟪u, v⟫ / ‖u‖ ^ 2) • u) (by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hu2, real_inner_comm u v]
      ring)
    have h2 : B u v = (∫ x in voronoiCell L,
        gaussWeight s x * (⟪x, u⟫ * ⟪x, v - (⟪u, v⟫ / ‖u‖ ^ 2) • u⟫)) +
          ⟪u, v⟫ / ‖u‖ ^ 2 * B u u := by
      have hadd : ∫ x in voronoiCell L,
          (gaussWeight s x * (⟪x, u⟫ * ⟪x, v - (⟪u, v⟫ / ‖u‖ ^ 2) • u⟫) +
          ⟪u, v⟫ / ‖u‖ ^ 2 * (gaussWeight s x * (⟪x, u⟫ * ⟪x, u⟫))) =
          (∫ x in voronoiCell L, gaussWeight s x * (⟪x, u⟫ * ⟪x, v - (⟪u, v⟫ / ‖u‖ ^ 2) • u⟫)) +
            ⟪u, v⟫ / ‖u‖ ^ 2 * B u u := by
        rw [hB u u, ← integral_const_mul]
        exact integral_add (hint _ _) ((hint _ _).const_mul _)
      rw [← hadd, hB]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [inner_sub_right, real_inner_smul_right]
      ring
    rw [h2, h, zero_add]
  have hscale : ∀ u : E, u ≠ 0 → B u u = ‖u‖ ^ 2 * B e e := by
    intro u hu
    have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    have hu₁ : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    rw [← hunit _ hu₁, hB, hB, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [real_inner_smul_right]
    field_simp
  have hpos : 0 < B e e := by
    rw [hB]
    have hball : Metric.ball (0 : E) (r / 2) ⊆ voronoiCell L :=
      Metric.ball_subset_closedBall.trans (closedBall_subset_voronoiCell hmin)
    have hnn : 0 ≤ᵐ[volume.restrict (voronoiCell L)]
        fun x => gaussWeight s x * (⟪x, e⟫ * ⟪x, e⟫) :=
      Filter.Eventually.of_forall fun x => mul_nonneg (gaussWeight_pos s x).le (mul_self_nonneg _)
    refine (setIntegral_pos_iff_support_of_nonneg_ae hnn (hint e e)).2 ?_
    have hUo : IsOpen (Metric.ball (0 : E) (r / 2) ∩ {x | ⟪x, e⟫ ≠ 0}) :=
      Metric.isOpen_ball.inter
        (isOpen_ne_fun (continuous_id.inner continuous_const) continuous_const)
    have hUne : (Metric.ball (0 : E) (r / 2) ∩ {x | ⟪x, e⟫ ≠ 0}).Nonempty := by
      refine ⟨(r / 4) • e, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, he, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      · change ⟪(r / 4) • e, e⟫ ≠ 0
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]
        positivity
    refine (hUo.measure_pos volume hUne).trans_le (measure_mono ?_)
    rintro x ⟨hx1, hx2⟩
    exact ⟨mul_ne_zero (gaussWeight_pos s x).ne' (mul_ne_zero hx2 hx2), hball hx1⟩
  refine ⟨B e e, hpos, fun u v => ?_⟩
  rw [← hB]
  rcases eq_or_ne u 0 with rfl | hu
  · simp [hB]
  · rw [hproj u v hu, hscale u hu, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hu))]
    exact mul_comm _ _

/-- **Local minima of the Voronoi mass are isotropic** (Theorem 3.1 with the first half of
Theorem 4.12 of Regev–Stephens-Davidowitz). If a full-rank lattice `L` minimizes
`A ↦ gaussMass s (voronoiCell (A L))` among determinant-one linear maps `A` near the identity,
then the Voronoi cell of `L` is in isotropic Gaussian position with parameter `s`. -/
theorem isGaussIsotropic_of_isLocalMin (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (s : ℝ) (hs : 0 < s)
    (hmin : ∀ᶠ A : E →L[ℝ] E in 𝓝 (ContinuousLinearMap.id ℝ E),
      LinearMap.det (A : E →ₗ[ℝ] E) = 1 →
        gaussMass s (voronoiCell L) ≤
          gaussMass s (voronoiCell (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)))) :
    IsGaussIsotropic s (voronoiCell L) :=
  isGaussIsotropic_of_forall_orthogonal L s fun u v huv =>
    setIntegral_gaussWeight_inner_mul_inner_eq_zero L hs hmin u v huv

end MathlibExt.GeometryOfNumbers
