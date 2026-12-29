/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathlibExt.LinearAlgebra.Matrix.Hankel
public import MathlibExt.NumberTheory.SchinzelZassenhaus.Defs

@[expose] public section

/-! # Hankel determinants of an integer series analytic off a small hedgehog vanish

Bertrandias' argument (Dimitrov, Section 4) for `f² = ∏_{b ∈ B} (1 - b X)`: the coefficients
are contour integrals around the hedgehog, so the Hankel determinants are bounded by
pairwise-distance products of points near it.

The proof:

1. `HankelBound.exists_sqrtProd_eq_tsum`: near `0` the series `f` is the principal branch of
   `∏ (1 - b w) ^ (1 / 2)`, so `F(x) = f(1/x)` extends holomorphically off the hedgehog and
   `a (r + 1) = (2πi)⁻¹ ∮ x^r F(x) dx` over a big circle (`HankelBound.circle_moment`).
2. `HankelBound.contour_deform` moves the circle to a smooth star-shaped curve within `δ` of
   the hedgehog (`HankelBound.exists_curve`).
3. `HankelBound.norm_det_moment_le` (Heine–Andréief) bounds the Hankel determinant by
   `(q ^ (k (k - 1) / 2))² C ^ k`, which is below `1` for large `k`; the determinant is an
   integer, so it vanishes.
-/

/-! ### The Heine–Andréief identity for moment determinants

For a finite measure `μ`, a bounded measurable curve `x` and an integrable weight `φ`, the
Hankel determinant of the moments `∫ x^n φ dμ` equals `(1/k!) ∫ V(x(t))² ∏ φ(t i) dμ^k`, where
`V` is the Vandermonde determinant. This gives the bound used in Bertrandias' argument.
-/

namespace MathlibExt.NumberTheory.SchinzelZassenhaus.HankelBound

section

open MeasureTheory Finset Matrix

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- A bounded continuous function of the points `x (t i)` times `∏ i, φ (t i)` is
integrable for the product measure. -/
private theorem integrable_mul_prod {k : ℕ} {x φ : α → ℂ} (hx : Measurable x) {C : ℝ}
    (hC : ∀ t, ‖x t‖ ≤ C) (hφ : Integrable φ μ) {g : (Fin k → ℂ) → ℂ} (hg : Continuous g) :
    Integrable (fun t : Fin k → α => g (fun i => x (t i)) * ∏ i, φ (t i))
      (Measure.pi fun _ => μ) := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ v ∈ Metric.closedBall (0 : Fin k → ℂ) (max C 0), ‖g v‖ ≤ c :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.bdd_mul (c := c) (Integrable.fintype_prod (fun _ => hφ)) ?_ ?_
  · exact (hg.measurable.comp (measurable_pi_iff.2 fun i =>
      hx.comp (measurable_pi_apply i))).aestronglyMeasurable
  · refine ae_of_all _ fun t => hc _ ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    exact fun i => (hC _).trans (le_max_left _ _)

/-- Expanding the determinant of the moment matrix `(∫ x^(i+j) φ)` by the Leibniz formula
turns it into one integral over `k` independent points. -/
private theorem det_moment_eq (k : ℕ) {x φ : α → ℂ} (hx : Measurable x) {C : ℝ}
    (hC : ∀ t, ‖x t‖ ≤ C) (hφ : Integrable φ μ) :
    (Matrix.of fun i j : Fin k => ∫ t, x t ^ ((i : ℕ) + j) * φ t ∂μ).det =
      ∫ t : Fin k → α, ((∏ i, x (t i) ^ (i : ℕ)) * (vandermonde fun i => x (t i)).det) *
        ∏ i, φ (t i) ∂(Measure.pi fun _ => μ) := by
  rw [Matrix.det_apply']
  simp only [Matrix.of_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin k), (∏ i, ∫ t, x t ^ ((σ i : ℕ) + i) * φ t ∂μ) =
      ∫ t : Fin k → α, ∏ i, (x (t i) ^ ((σ i : ℕ) + i) * φ (t i)) ∂(Measure.pi fun _ => μ) :=
    fun σ => (integral_fintype_prod_eq_prod (fun i s => x s ^ ((σ i : ℕ) + i) * φ s)).symm
  simp_rw [h1, ← integral_const_mul]
  rw [← integral_finsetSum]
  · congr 1
    ext t
    rw [← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [transpose_apply, vandermonde_apply, prod_mul_distrib, pow_add]
    ring
  · intro σ _
    have := integrable_mul_prod (μ := μ) (k := k) hx hC hφ
      (g := fun v => ∏ i, v i ^ ((σ i : ℕ) + i)) (by fun_prop)
    refine (this.const_mul (((Equiv.Perm.sign σ : ℤ) : ℂ))).congr (ae_of_all _ fun t => ?_)
    simp only [prod_mul_distrib]

/-- Permuting the coordinates preserves the product measure. -/
private theorem integral_perm (k : ℕ) (F : (Fin k → α) → ℂ) (τ : Equiv.Perm (Fin k)) :
    ∫ t, F (fun i => t (τ i)) ∂(Measure.pi fun _ => μ) = ∫ t, F t ∂(Measure.pi fun _ => μ) := by
  have := measurePreserving_piCongrLeft (fun _ : Fin k => μ) τ
  rw [← this.integral_comp']
  congr 1
  ext t
  congr 1
  ext i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]

end

section

open MeasureTheory Finset Matrix

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- The Leibniz expansion of a Vandermonde determinant. -/
private theorem det_vandermonde_eq_sum {k : ℕ} (v : Fin k → ℂ) :
    (vandermonde v).det = ∑ σ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, v i ^ (σ i : ℕ) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp [transpose_apply, vandermonde_apply]

/-- **Heine–Andréief identity.** Let `μ` be a finite measure, `x` measurable with `‖x t‖ ≤ C`
for all `t`, and `φ` integrable for `μ`. For any natural number `k`, the determinant of the
`k × k` matrix of moments `∫ x^(i+j) φ dμ`, indexed from zero, times `k!` equals the integral
against `μ^k` of the squared Vandermonde determinant of `x (t i)` times `∏ i, φ (t i)`. -/
theorem andreief (k : ℕ) {x φ : α → ℂ} (hx : Measurable x) {C : ℝ}
    (hC : ∀ t, ‖x t‖ ≤ C) (hφ : Integrable φ μ) :
    (k.factorial : ℂ) * (Matrix.of fun i j : Fin k => ∫ t, x t ^ ((i : ℕ) + j) * φ t ∂μ).det =
      ∫ t : Fin k → α, (vandermonde fun i => x (t i)).det ^ 2 *
        ∏ i, φ (t i) ∂(Measure.pi fun _ => μ) := by
  rw [det_moment_eq k hx hC hφ]
  set I := ∫ t : Fin k → α, ((∏ i, x (t i) ^ (i : ℕ)) * (vandermonde fun i => x (t i)).det) *
        ∏ i, φ (t i) ∂(Measure.pi fun _ => μ)
  have hτ : ∀ τ : Equiv.Perm (Fin k), I = ∫ t : Fin k → α,
      ((((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i, x (t i) ^ (τ i : ℕ)) *
        (vandermonde fun i => x (t i)).det) * ∏ i, φ (t i) ∂(Measure.pi fun _ => μ) := by
    intro τ
    refine (integral_perm (μ := μ) k (fun t : Fin k → α => ((∏ i, x (t i) ^ (i : ℕ)) *
      (vandermonde fun i => x (t i)).det) * ∏ i, φ (t i)) τ.symm).symm.trans ?_
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    have hv : (vandermonde fun i => x (t (τ.symm i))) =
        (vandermonde fun i => x (t i)).submatrix τ.symm id := by
      ext i j; simp [vandermonde_apply]
    have hp1 : (∏ i, x (t (τ.symm i)) ^ (i : ℕ)) = ∏ i, x (t i) ^ (τ i : ℕ) := by
      rw [← Equiv.prod_comp τ.symm (fun i => x (t i) ^ (τ i : ℕ))]
      simp
    have hp2 : (∏ i, φ (t (τ.symm i))) = ∏ i, φ (t i) :=
      Equiv.prod_comp τ.symm (fun i => φ (t i))
    rw [hv, Matrix.det_permute, hp1, hp2, Equiv.Perm.sign_symm]
    ring
  have hint : ∀ τ : Equiv.Perm (Fin k), Integrable (fun t : Fin k → α =>
      ((((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i, x (t i) ^ (τ i : ℕ)) *
        (vandermonde fun i => x (t i)).det) * ∏ i, φ (t i)) (Measure.pi fun _ => μ) := by
    intro τ
    exact integrable_mul_prod hx hC hφ (g := fun v => (((Equiv.Perm.sign τ : ℤ) : ℂ) *
      ∏ i, v i ^ (τ i : ℕ)) * (vandermonde v).det) (by
        refine Continuous.mul (by fun_prop) ?_
        simp_rw [det_vandermonde_eq_sum]
        fun_prop)
  calc (k.factorial : ℂ) * I = ∑ τ : Equiv.Perm (Fin k), I := by
        simp [Finset.card_univ, Fintype.card_perm]
    _ = ∑ τ : Equiv.Perm (Fin k), ∫ t : Fin k → α,
      ((((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i, x (t i) ^ (τ i : ℕ)) *
        (vandermonde fun i => x (t i)).det) * ∏ i, φ (t i) ∂(Measure.pi fun _ => μ) :=
        Finset.sum_congr rfl fun τ _ => hτ τ
    _ = _ := by
      rw [← integral_finsetSum _ fun τ _ => hint τ]
      congr 1
      ext t
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← det_vandermonde_eq_sum]
      ring

/-- The Hankel determinant of the moments `∫ x^n φ dμ` is at most `V² (∫ ‖φ‖)^k` when every
Vandermonde determinant of `k` points of the curve `x` is at most `V`. -/
private theorem norm_det_moment_le (k : ℕ) {x φ : α → ℂ} (hx : Measurable x) {C : ℝ}
    (hC : ∀ t, ‖x t‖ ≤ C) (hφ : Integrable φ μ) {V : ℝ}
    (hV : ∀ t : Fin k → α, ‖(vandermonde fun i => x (t i)).det‖ ≤ V) :
    ‖(Matrix.of fun i j : Fin k => ∫ t, x t ^ ((i : ℕ) + j) * φ t ∂μ).det‖ ≤
      V ^ 2 * (∫ t, ‖φ t‖ ∂μ) ^ k := by
  have hk : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 k.factorial_ne_zero
  have hint : Integrable (fun t : Fin k → α => V ^ 2 * ∏ i, ‖φ (t i)‖) (Measure.pi fun _ => μ) :=
    (Integrable.fintype_prod (f := fun _ s => ‖φ s‖) (fun _ => hφ.norm)).const_mul _
  calc _ ≤ ‖(k.factorial : ℂ) * (Matrix.of fun i j : Fin k =>
          ∫ t, x t ^ ((i : ℕ) + j) * φ t ∂μ).det‖ := by
        rw [norm_mul, Complex.norm_natCast]
        exact le_mul_of_one_le_left (norm_nonneg _) hk
    _ ≤ ∫ t : Fin k → α, V ^ 2 * ∏ i, ‖φ (t i)‖ ∂(Measure.pi fun _ => μ) := by
        rw [andreief k hx hC hφ]
        refine norm_integral_le_of_norm_le hint (ae_of_all _ fun t => ?_)
        rw [norm_mul, norm_pow, norm_prod]
        gcongr
        exact hV t
    _ = V ^ 2 * (∫ t, ‖φ t‖ ∂μ) ^ k := by
        rw [integral_const_mul, integral_fintype_prod_eq_pow (fun s => ‖φ s‖), Fintype.card_fin]

end

end MathlibExt.NumberTheory.SchinzelZassenhaus.HankelBound

/-! ### A smooth star-shaped curve near a hedgehog

Given a hedgehog `⋃_{b ∈ B} [0, b]` and `δ > 0`, we build a smooth periodic radius function `ρ`
whose curve `ρ(θ) e^{iθ}` stays within `δ` of the hedgehog and crosses each spike direction
beyond the spike's tip, so that the radial homotopy to a big circle avoids the hedgehog.
-/

namespace MathlibExt.NumberTheory.SchinzelZassenhaus.HankelBound

section

open Finset Real

/-- A smooth periodic bump peaking (with value `1`) in the direction `u`. -/
private noncomputable def bump (m : ℕ) (u : ℂ) (θ : ℝ) : ℝ :=
  (1 - ‖Complex.exp (θ * Complex.I) - u‖ ^ 2 / 4) ^ m

/-- The bump is `C¹`. -/
private theorem contDiff_bump (m : ℕ) (u : ℂ) : ContDiff ℝ 1 (bump m u) := by
  unfold bump
  have h1 : ContDiff ℝ 1 (fun θ : ℝ => Complex.exp (θ * Complex.I) - u) := by
    have : ContDiff ℝ 1 (fun θ : ℝ => (θ : ℂ) * Complex.I) :=
      Complex.ofRealCLM.contDiff.mul contDiff_const
    exact (((Complex.contDiff_exp (n := 1)).restrict_scalars (𝕜 := ℝ) (𝕜' := ℂ)).comp
      this).sub contDiff_const
  exact (contDiff_const.sub ((h1.norm_sq ℝ).div_const 4)).pow m

/-- Two points of the unit circle are at distance at most `2`. -/
private theorem norm_exp_sub_le {u : ℂ} (hu : ‖u‖ = 1) (θ : ℝ) :
    ‖Complex.exp (θ * Complex.I) - u‖ ≤ 2 := by
  calc _ ≤ ‖Complex.exp (θ * Complex.I)‖ + ‖u‖ := norm_sub_le _ _
    _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, hu]; norm_num

/-- The bump is nonnegative. -/
private theorem bump_nonneg (m : ℕ) {u : ℂ} (hu : ‖u‖ = 1) (θ : ℝ) : 0 ≤ bump m u θ := by
  unfold bump
  have := norm_exp_sub_le hu θ
  have h0 := norm_nonneg (Complex.exp (θ * Complex.I) - u)
  apply pow_nonneg
  nlinarith

/-- The bump is at most `1`. -/
private theorem bump_le_one (m : ℕ) {u : ℂ} (hu : ‖u‖ = 1) (θ : ℝ) : bump m u θ ≤ 1 := by
  unfold bump
  have := norm_exp_sub_le hu θ
  have h0 := norm_nonneg (Complex.exp (θ * Complex.I) - u)
  apply pow_le_one₀ <;> nlinarith

/-- The bump equals `1` in its own direction. -/
private theorem bump_eq_one (m : ℕ) {u : ℂ} {θ : ℝ} (h : Complex.exp (θ * Complex.I) = u) :
    bump m u θ = 1 := by
  simp [bump, h]

/-- The bump is small away from its direction. -/
private theorem bump_le_of (m : ℕ) {u : ℂ} (hu : ‖u‖ = 1) {θ d : ℝ} (hd0 : 0 ≤ d)
    (h : d ≤ ‖Complex.exp (θ * Complex.I) - u‖) : bump m u θ ≤ (1 - d ^ 2 / 4) ^ m := by
  unfold bump
  have := norm_exp_sub_le hu θ
  apply pow_le_pow_left₀
  · nlinarith
  · nlinarith

/-- The bump is `2π`-periodic. -/
private theorem bump_two_pi (m : ℕ) (u : ℂ) : bump m u (2 * π) = bump m u 0 := by
  simp only [bump]
  congr 4
  push_cast
  rw [Complex.exp_two_pi_mul_I]
  simp

end

section

open Finset Real

/-- The direction `b / ‖b‖` of a complex number. -/
private noncomputable def dir (b : ℂ) : ℂ := b / (‖b‖ : ℂ)

/-- A direction has norm `1`. -/
private theorem norm_dir {b : ℂ} (hb : b ≠ 0) : ‖dir b‖ = 1 := by
  simp [dir, hb]

/-- Every complex number is its norm times its direction. -/
private theorem eq_norm_mul_dir (b : ℂ) : b = (‖b‖ : ℂ) * dir b := by
  by_cases hb : b = 0
  · simp [hb, dir]
  · rw [dir, mul_div_cancel₀]
    exact_mod_cast (norm_ne_zero_iff.2 hb)

/-- The direction of `b = ‖b‖ e` is `e`. -/
private theorem dir_eq_of_eq {b e : ℂ} (hb : b ≠ 0) (h : b = (‖b‖ : ℂ) * e) : dir b = e := by
  have : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hb)
  rw [dir, div_eq_iff this, mul_comm]
  exact h

/-- A positive function on the distinct pairs of a finite set is bounded below by a positive
constant. -/
private theorem exists_sep (S : Finset ℂ) (f : ℂ → ℂ → ℝ)
    (hf : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → 0 < f b c) : ∃ g > 0, ∀ b ∈ S, ∀ c ∈ S, b ≠ c → g ≤ f b c := by
  classical
  set P := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  by_cases hP : P.Nonempty
  · obtain ⟨p, hp, hmin⟩ := P.exists_min_image (fun p => f p.1 p.2) hP
    have hp' := Finset.mem_filter.1 hp
    refine ⟨f p.1 p.2, hf _ (Finset.mem_product.1 hp'.1).1 _ (Finset.mem_product.1 hp'.1).2
      hp'.2, fun b hb c hc hbc => ?_⟩
    exact hmin (b, c) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hb, hc⟩, hbc⟩)
  · refine ⟨1, one_pos, fun b hb c hc hbc => ?_⟩
    exact absurd ⟨(b, c), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hb, hc⟩, hbc⟩⟩ hP

end

section

open Finset Real

/-- The points `s b`, `0 ≤ s ≤ 1`, lie on the hedgehog. -/
private theorem mem_hedgehog_of {S : Finset ℂ} {b : ℂ} (hb : b ∈ S) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : (s : ℂ) * b ∈ hedgehog S := by
  refine Set.mem_iUnion₂.2 ⟨b, hb, ?_⟩
  rw [segment_eq_image]
  exact ⟨s, ⟨hs0, hs1⟩, by simp [Complex.real_smul]⟩

/-- **A star-shaped curve hugging the hedgehog**: a `C¹`, `2π`-periodic, positive, bounded radius
function `ρ` such that the curve `ρ(θ) e^{iθ}` stays within `δ` of the hedgehog and passes
beyond the tip of every spike in its direction. -/
private theorem exists_curve (B : Multiset ℂ) (hB0 : ∀ b ∈ B, b ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ 1 ρ ∧ ρ (2 * π) = ρ 0 ∧ (∃ M, ∀ θ, 0 < ρ θ ∧ ρ θ ≤ M) ∧
      (∀ θ : ℝ, ∀ b ∈ B, b = (‖b‖ : ℂ) * Complex.exp (θ * Complex.I) → ‖b‖ < ρ θ) ∧
      ∀ θ : ℝ, Metric.infDist ((ρ θ : ℂ) * Complex.exp (θ * Complex.I))
        (hedgehog B.toFinset) ≤ δ := by
  classical
  set S := B.toFinset with hSdef
  have hS0 : ∀ b ∈ S, b ≠ 0 := fun b hb => hB0 b (Multiset.mem_toFinset.1 hb)
  set S' := S.filter (fun b => ∀ c ∈ S, dir c = dir b → ‖c‖ ≤ ‖b‖) with hS'def
  have hS'S : ∀ b ∈ S', b ∈ S := fun b hb => (Finset.mem_filter.1 hb).1
  have hrep : ∀ b ∈ S, ∃ c ∈ S', dir c = dir b ∧ ‖b‖ ≤ ‖c‖ := by
    intro b hb
    obtain ⟨c, hc, hmax⟩ := (S.filter (fun c => dir c = dir b)).exists_max_image (‖·‖)
      ⟨b, Finset.mem_filter.2 ⟨hb, rfl⟩⟩
    have hc' := Finset.mem_filter.1 hc
    refine ⟨c, Finset.mem_filter.2 ⟨hc'.1, fun c' hc'S hdir => ?_⟩, hc'.2,
      hmax b (Finset.mem_filter.2 ⟨hb, rfl⟩)⟩
    exact hmax c' (Finset.mem_filter.2 ⟨hc'S, hdir.trans hc'.2⟩)
  have hinj : ∀ b ∈ S', ∀ c ∈ S', dir b = dir c → b = c := by
    intro b hb c hc h
    have h1 := (Finset.mem_filter.1 hb).2 c (hS'S c hc) h.symm
    have h2 := (Finset.mem_filter.1 hc).2 b (hS'S b hb) h
    rw [eq_norm_mul_dir b, eq_norm_mul_dir c, h, le_antisymm h2 h1]
  obtain ⟨g, hg0, hg⟩ := exists_sep S' (fun b c => ‖dir b - dir c‖) (fun b hb c hc hbc =>
    norm_pos_iff.2 (sub_ne_zero.2 fun h => hbc (hinj b hb c hc h)))
  set ε := min (δ / 6) 1 with hε
  have hε0 : 0 < ε := lt_min (by linarith) one_pos
  have hε6 : ε ≤ δ / 6 := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  set Lm := ∑ b ∈ S', ‖b‖ with hLm
  have hLm0 : 0 ≤ Lm := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set T := ∑ b ∈ S', (‖b‖ + ε) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  set d := min (min (g / 2) (δ / (2 * (Lm + 3)))) 1 with hd
  have hd0 : 0 < d := lt_min (lt_min (by linarith) (by positivity)) one_pos
  have hdg : d ≤ g / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hdδ : d ≤ δ / (2 * (Lm + 3)) := (min_le_left _ _).trans (min_le_right _ _)
  have hd1 : d ≤ 1 := min_le_right _ _
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 - d ^ 2 / 4) ^ m < ε / (T + 1) :=
    exists_pow_lt_of_lt_one (div_pos hε0 (by linarith)) (by nlinarith)
  set σ := (1 - d ^ 2 / 4) ^ m with hσ
  have hσ0 : 0 ≤ σ := pow_nonneg (by nlinarith) _
  have hσT : σ * T ≤ ε := by
    have : σ * (T + 1) ≤ ε := by
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < T + 1)).1 hm
      linarith
    nlinarith
  let ρ : ℝ → ℝ := fun θ => ε + ∑ b ∈ S', (‖b‖ + ε) * bump m (dir b) θ
  have hbnn : ∀ b ∈ S', ∀ θ, 0 ≤ bump m (dir b) θ := fun b hb θ =>
    bump_nonneg m (norm_dir (hS0 b (hS'S b hb))) θ
  have hb1 : ∀ b ∈ S', ∀ θ, bump m (dir b) θ ≤ 1 := fun b hb θ =>
    bump_le_one m (norm_dir (hS0 b (hS'S b hb))) θ
  have hsum_nn : ∀ θ, 0 ≤ ∑ b ∈ S', (‖b‖ + ε) * bump m (dir b) θ := fun θ =>
    Finset.sum_nonneg fun b hb => mul_nonneg (by positivity) (hbnn b hb θ)
  refine ⟨ρ, ?_, ?_, ⟨ε + T, fun θ => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · exact contDiff_const.add (ContDiff.sum fun b _ => contDiff_const.mul (contDiff_bump m _))
  · simp only [ρ, bump_two_pi]
  · have := hsum_nn θ
    simp only [ρ]; linarith
  · simp only [ρ, hT]
    gcongr with b hb
    calc (‖b‖ + ε) * bump m (dir b) θ ≤ (‖b‖ + ε) * 1 :=
          mul_le_mul_of_nonneg_left (hb1 b hb θ) (by positivity)
      _ = ‖b‖ + ε := mul_one _
  · intro θ b hb hbe
    obtain ⟨c, hc, hdir, hbc⟩ := hrep b (Multiset.mem_toFinset.2 hb)
    have hdb : dir b = Complex.exp (θ * Complex.I) := dir_eq_of_eq (hB0 b hb) hbe
    have h1 : bump m (dir c) θ = 1 := bump_eq_one m (by rw [hdir, hdb])
    have h2 : (‖c‖ + ε) * bump m (dir c) θ ≤ ∑ b ∈ S', (‖b‖ + ε) * bump m (dir b) θ :=
      Finset.single_le_sum (f := fun b => (‖b‖ + ε) * bump m (dir b) θ)
        (fun b hb => mul_nonneg (by positivity) (hbnn b hb θ)) hc
    rw [h1, mul_one] at h2
    simp only [ρ]
    linarith
  · intro θ
    set e := Complex.exp (θ * Complex.I) with he
    have he1 : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hρ0 : 0 < ρ θ := by have := hsum_nn θ; simp only [ρ]; linarith
    have hxn : ‖(ρ θ : ℂ) * e‖ = ρ θ := by
      rw [norm_mul, he1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
    by_cases hS'e : S'.Nonempty
    swap
    · have hSe : S = ∅ := by
        by_contra h
        obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 h
        obtain ⟨c, hc, -⟩ := hrep b hb
        exact hS'e ⟨c, hc⟩
      have : hedgehog S = ∅ := by simp [hedgehog, hSe]
      rw [this, Metric.infDist_empty]
      exact hδ.le
    obtain ⟨b₀, hb₀, hmin⟩ := S'.exists_min_image (fun b => ‖e - dir b‖) hS'e
    have hb₀S := hS'S b₀ hb₀
    have hb₀0 := hS0 b₀ hb₀S
    have h0K : (0 : ℂ) ∈ hedgehog S := by
      simpa using mem_hedgehog_of hb₀S le_rfl zero_le_one
    by_cases hfar : d ≤ ‖e - dir b₀‖
    · have hall : ∀ b ∈ S', bump m (dir b) θ ≤ σ := fun b hb =>
        bump_le_of m (norm_dir (hS0 b (hS'S b hb))) hd0.le (hfar.trans (hmin b hb))
      have hρ : ρ θ ≤ 2 * ε := by
        have : ∑ b ∈ S', (‖b‖ + ε) * bump m (dir b) θ ≤ ∑ b ∈ S', (‖b‖ + ε) * σ :=
          Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hall b hb) (by positivity)
        rw [← Finset.sum_mul] at this
        simp only [ρ]
        nlinarith
      calc Metric.infDist ((ρ θ : ℂ) * e) (hedgehog S) ≤ dist ((ρ θ : ℂ) * e) 0 :=
            Metric.infDist_le_dist_of_mem h0K
        _ = ρ θ := by rw [dist_zero_right, hxn]
        _ ≤ δ := by linarith
    · rw [not_le] at hfar
      have hother : ∀ c ∈ S'.erase b₀, bump m (dir c) θ ≤ σ := by
        intro c hc
        obtain ⟨hne, hcS'⟩ := Finset.mem_erase.1 hc
        have h1 := hg c hcS' b₀ hb₀ hne
        have h2 : ‖dir c - dir b₀‖ ≤ ‖e - dir b₀‖ + ‖e - dir c‖ := by
          calc ‖dir c - dir b₀‖ = ‖(e - dir b₀) - (e - dir c)‖ := by congr 1; ring
            _ ≤ ‖e - dir b₀‖ + ‖e - dir c‖ := norm_sub_le _ _
        exact bump_le_of m (norm_dir (hS0 c (hS'S c hcS'))) hd0.le (by linarith)
      set L := ‖b₀‖ with hL
      have hL0 : 0 < L := norm_pos_iff.2 hb₀0
      have hLLm : L ≤ Lm := Finset.single_le_sum (f := fun b => ‖b‖)
        (fun _ _ => norm_nonneg _) hb₀
      have hρ : ρ θ ≤ L + 3 * ε := by
        have hsplit := Finset.add_sum_erase S' (fun b => (‖b‖ + ε) * bump m (dir b) θ) hb₀
        have h1 : ∑ b ∈ S'.erase b₀, (‖b‖ + ε) * bump m (dir b) θ ≤
            ∑ b ∈ S'.erase b₀, (‖b‖ + ε) * σ :=
          Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hother b hb) (by positivity)
        have h2 : ∑ b ∈ S'.erase b₀, (‖b‖ + ε) * σ ≤ T * σ := by
          rw [← Finset.sum_mul, hT]
          exact mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ => by positivity)) hσ0
        have h3 : (L + ε) * bump m (dir b₀) θ ≤ L + ε := by
          calc (L + ε) * bump m (dir b₀) θ ≤ (L + ε) * 1 :=
                mul_le_mul_of_nonneg_left (hb1 b₀ hb₀ θ) (by positivity)
            _ = L + ε := mul_one _
        simp only [ρ]
        rw [← hsplit]
        nlinarith
      set t := ρ θ with ht
      set s := min t L with hs
      have hs0 : 0 ≤ s := le_min hρ0.le hL0.le
      have hsL : s ≤ L := min_le_right _ _
      have hst : s ≤ t := min_le_left _ _
      have hts : t - s ≤ 3 * ε := by
        rcases le_total t L with h | h
        · rw [hs, min_eq_left h]; linarith
        · rw [hs, min_eq_right h]; linarith
      have hmem : ((s / L : ℝ) : ℂ) * b₀ ∈ hedgehog S :=
        mem_hedgehog_of hb₀S (div_nonneg hs0 hL0.le) ((div_le_one hL0).2 hsL)
      have hp : ((s / L : ℝ) : ℂ) * b₀ = (s : ℂ) * dir b₀ := by
        rw [dir, ← hL]
        have : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
        push_cast
        field_simp
      have hdist : dist ((t : ℂ) * e) ((s : ℂ) * dir b₀) ≤ t * ‖e - dir b₀‖ + (t - s) := by
        rw [dist_eq_norm]
        calc ‖(t : ℂ) * e - (s : ℂ) * dir b₀‖ =
              ‖(t : ℂ) * (e - dir b₀) + ((t - s : ℝ) : ℂ) * dir b₀‖ := by
              congr 1; push_cast; ring
          _ ≤ ‖(t : ℂ) * (e - dir b₀)‖ + ‖((t - s : ℝ) : ℂ) * dir b₀‖ := norm_add_le _ _
          _ = t * ‖e - dir b₀‖ + (t - s) := by
              rw [norm_mul, norm_mul, norm_dir hb₀0, mul_one, Complex.norm_real,
                Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ0,
                abs_of_nonneg (by linarith)]
      have hkey : t * ‖e - dir b₀‖ ≤ δ / 2 := by
        have h1 : t * ‖e - dir b₀‖ ≤ (Lm + 3) * d := by
          have := norm_nonneg (e - dir b₀)
          calc t * ‖e - dir b₀‖ ≤ (Lm + 3) * ‖e - dir b₀‖ := by
                gcongr; linarith
            _ ≤ (Lm + 3) * d := by gcongr
        have h2 : (Lm + 3) * d ≤ δ / 2 := by
          rw [le_div_iff₀ (by positivity)] at hdδ
          nlinarith
        linarith
      calc Metric.infDist ((t : ℂ) * e) (hedgehog S) ≤ dist ((t : ℂ) * e) ((s : ℂ) * dir b₀) := by
            rw [← hp]; exact Metric.infDist_le_dist_of_mem hmem
        _ ≤ δ := by linarith

end

section

open Finset Real

/-- The complement of the hedgehog (and of `0`), where `z ↦ sqrtProd B z⁻¹` is holomorphic. -/
private def goodSet (B : Multiset ℂ) : Set ℂ :=
  {z | z ≠ 0 ∧ ∀ b ∈ B, 1 - b * z⁻¹ ∈ Complex.slitPlane}

/-- The complement of the hedgehog is open. -/
private theorem isOpen_goodSet (B : Multiset ℂ) : IsOpen (goodSet B) := by
  classical
  have : goodSet B = {z : ℂ | z ≠ 0} ∩ ⋂ b ∈ B.toFinset,
      ({z : ℂ | z ≠ 0} ∩ (fun z : ℂ => 1 - b * z⁻¹) ⁻¹' Complex.slitPlane) := by
    ext z
    simp only [goodSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Multiset.mem_toFinset, Set.mem_preimage]
    constructor
    · rintro ⟨hz, h⟩; exact ⟨hz, fun b hb => ⟨hz, h b hb⟩⟩
    · rintro ⟨hz, h⟩; exact ⟨hz, fun b hb => (h b hb).2⟩
  rw [this]
  refine isOpen_ne.inter (Set.Finite.isOpen_biInter (Finset.finite_toSet _) fun b _ => ?_)
  have hc : ContinuousOn (fun z : ℂ => 1 - b * z⁻¹) {z | z ≠ 0} :=
    continuousOn_const.sub (continuousOn_const.mul (continuousOn_inv₀))
  exact hc.isOpen_inter_preimage isOpen_ne Complex.isOpen_slitPlane

/-- A point `t e^{iθ}` lies off the hedgehog when it is beyond the tip of every spike in its
direction. -/
private theorem mem_goodSet_of {B : Multiset ℂ} {t θ : ℝ} (ht : 0 < t)
    (h : ∀ b ∈ B, b = (‖b‖ : ℂ) * Complex.exp (θ * Complex.I) → ‖b‖ < t) :
    (t : ℂ) * Complex.exp (θ * Complex.I) ∈ goodSet B := by
  set z := (t : ℂ) * Complex.exp (θ * Complex.I) with hz
  have hz0 : z ≠ 0 := mul_ne_zero (by exact_mod_cast ht.ne') (Complex.exp_ne_zero _)
  refine ⟨hz0, fun b hb => ?_⟩
  by_contra hns
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hns
  set w := b * z⁻¹ with hw
  have him : w.im = 0 := by simpa using hns.2
  have hre : 1 ≤ w.re := by simpa using hns.1
  have hwr : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hbw : b = w * z := by rw [hw, mul_assoc, inv_mul_cancel₀ hz0, mul_one]
  have hnb : ‖b‖ = w.re * t := by
    rw [hbw, norm_mul, hwr, hz, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht,
      abs_of_pos (by linarith)]
    simp
  have hb' : b = (w.re : ℂ) * z := by rw [← hwr]; exact hbw
  have := h b hb (by rw [hnb, hb', hz]; push_cast; ring)
  nlinarith

end

end MathlibExt.NumberTheory.SchinzelZassenhaus.HankelBound

/-! ### Deforming a circle to a star-shaped curve

The integral of a holomorphic differential `G(z) dz` along the closed curve `ρ(θ) e^{iθ}` does
not change along the radial homotopy to a circle, as long as the homotopy avoids the
singularities. The proof differentiates under the integral sign in the homotopy parameter,
swaps the integrals and uses periodicity.
-/

namespace MathlibExt.NumberTheory.SchinzelZassenhaus.HankelBound

section

open MeasureTheory Set Real

/-- The derivative of `θ ↦ e^{iθ}`. -/
private theorem hasDerivAt_expI (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => Complex.exp (θ * Complex.I))
      (Complex.exp (θ * Complex.I) * Complex.I) θ := by
  have := ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp
  simpa using this

/-- The radial homotopy `((1 - s) ρ(θ) + s R) e^{iθ}`. -/
private noncomputable def rγ (ρ : ℝ → ℝ) (R s θ : ℝ) : ℂ :=
  (((1 - s) * ρ θ + s * R : ℝ) : ℂ) * Complex.exp (θ * Complex.I)

/-- `∂_θ` of the radial homotopy. -/
private noncomputable def rγθ (ρ ρ' : ℝ → ℝ) (R s θ : ℝ) : ℂ :=
  (((1 - s) * ρ' θ : ℝ) + (((1 - s) * ρ θ + s * R : ℝ) : ℂ) * Complex.I) *
    Complex.exp (θ * Complex.I)

/-- `∂_s` of the radial homotopy. -/
private noncomputable def rγs (ρ : ℝ → ℝ) (R θ : ℝ) : ℂ :=
  ((R - ρ θ : ℝ) : ℂ) * Complex.exp (θ * Complex.I)

/-- `∂_s ∂_θ` of the radial homotopy. -/
private noncomputable def rγsθ (ρ ρ' : ℝ → ℝ) (R θ : ℝ) : ℂ :=
  ((-ρ' θ : ℝ) + ((R - ρ θ : ℝ) : ℂ) * Complex.I) * Complex.exp (θ * Complex.I)

/-- The common mixed derivative of the two integrands. -/
private noncomputable def rD (G : ℂ → ℂ) (ρ ρ' : ℝ → ℝ) (R s θ : ℝ) : ℂ :=
  deriv G (rγ ρ R s θ) * rγs ρ R θ * rγθ ρ ρ' R s θ + G (rγ ρ R s θ) * rγsθ ρ ρ' R θ

/-- **Contour deformation** along the radial homotopy `((1 - s) ρ(θ) + s R) e^{iθ}`: for `G`
holomorphic on an open set containing the homotopy, the integral of `G(z) dz` over the closed
star-shaped curve `ρ(θ) e^{iθ}` equals the integral over the circle of radius `R`. -/
private theorem contour_deform {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U)
    {ρ ρ' : ℝ → ℝ} (hρ : ∀ θ, HasDerivAt ρ (ρ' θ) θ) (hρ' : Continuous ρ')
    (hper : ρ (2 * π) = ρ 0) (R : ℝ)
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc 0 (2 * π), rγ ρ R s θ ∈ U) :
    ∫ θ in (0)..(2 * π), G (ρ θ * Complex.exp (θ * Complex.I)) *
        ((ρ' θ + ρ θ * Complex.I) * Complex.exp (θ * Complex.I)) =
      ∫ θ in (0)..(2 * π), G (R * Complex.exp (θ * Complex.I)) *
        (R * Complex.I * Complex.exp (θ * Complex.I)) := by
  have hρc : Continuous ρ := continuous_iff_continuousAt.2 fun θ => (hρ θ).continuousAt
  let r : ℝ → ℝ → ℝ := fun s θ => (1 - s) * ρ θ + s * R
  let γ : ℝ → ℝ → ℂ := rγ ρ R
  let γθ : ℝ → ℝ → ℂ := rγθ ρ ρ' R
  let γs : ℝ → ℂ := rγs ρ R
  let γsθ : ℝ → ℂ := rγsθ ρ ρ' R
  let D : ℝ → ℝ → ℂ := rD G ρ ρ' R
  have hγU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc 0 (2 * π), γ s θ ∈ U := hmem
  have hGd : ∀ z ∈ U, HasDerivAt G (deriv G z) z := fun z hz =>
    (hG.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  -- derivatives of the pieces
  have hr : ∀ s θ, HasDerivAt (fun s : ℝ => (1 - s) * ρ θ + s * R) (R - ρ θ) s := by
    intro s θ
    have := ((hasDerivAt_id s).mul_const (R - ρ θ)).const_add (ρ θ)
    convert this using 1
    · ext s; simp; ring
    · simp
  have dγs : ∀ s θ, HasDerivAt (fun s => γ s θ) (γs θ) s := fun s θ =>
    (hr s θ).ofReal_comp.mul_const (Complex.exp (θ * Complex.I))
  have dγθs : ∀ s θ, HasDerivAt (fun s => γθ s θ) (γsθ θ) s := by
    intro s θ
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) * ρ' θ) (-ρ' θ) s := by
      have := ((hasDerivAt_id s).mul_const (-ρ' θ)).const_add (ρ' θ)
      convert this using 1
      · ext s; simp; ring
      · simp
    exact (h1.ofReal_comp.add ((hr s θ).ofReal_comp.mul_const Complex.I)).mul_const
      (Complex.exp (θ * Complex.I))
  have dγθ : ∀ s θ, HasDerivAt (fun θ => γ s θ) (γθ s θ) θ := by
    intro s θ
    have h1 : HasDerivAt (fun θ : ℝ => (1 - s) * ρ θ + s * R) ((1 - s) * ρ' θ) θ :=
      ((hρ θ).const_mul (1 - s)).add_const (s * R)
    exact (h1.ofReal_comp.mul (hasDerivAt_expI θ)).congr_deriv (by simp only [γθ, rγθ]; ring)
  have dγsθ : ∀ θ, HasDerivAt γs (γsθ θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => R - ρ θ) (-ρ' θ) θ := (hρ θ).const_sub R
    exact (h1.ofReal_comp.mul (hasDerivAt_expI θ)).congr_deriv (by simp only [γsθ, rγsθ]; ring)
  -- the two families of integrands
  let g : ℝ → ℝ → ℂ := fun s θ => G (γ s θ) * γθ s θ
  let h : ℝ → ℝ → ℂ := fun s θ => G (γ s θ) * γs θ
  have dg : ∀ θ ∈ Icc 0 (2 * π), ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => g s θ) (D s θ) s := by
    intro θ hθ s hs
    exact ((hGd _ (hγU s hs θ hθ)).comp s (dγs s θ)).mul (dγθs s θ)
  have dh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc 0 (2 * π),
      HasDerivAt (fun θ => h s θ) (D s θ) θ := by
    intro s hs θ hθ
    exact (((hGd _ (hγU s hs θ hθ)).comp θ (dγθ s θ)).mul (dγsθ θ)).congr_deriv
      (by simp only [D, rD, Function.comp]; ring)
  -- continuity
  have hG'c : ContinuousOn (deriv G) U :=
    (hG.contDiffOn hU (n := 1)).continuousOn_deriv_of_isOpen hU le_rfl
  have hGc : ContinuousOn G U := hG.continuousOn
  have hγc : Continuous (fun p : ℝ × ℝ => γ p.1 p.2) := by simp only [γ, rγ]; fun_prop
  have hmaps : MapsTo (fun p : ℝ × ℝ => γ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 (2 * π)) U :=
    fun p hp => hγU _ hp.1 _ hp.2
  have hDc : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Icc 0 1 ×ˢ Icc 0 (2 * π)) := by
    have h1 := hG'c.comp hγc.continuousOn hmaps
    have h2 := hGc.comp hγc.continuousOn hmaps
    have h3 : Continuous (fun p : ℝ × ℝ => γs p.2) := by simp only [γs, rγs]; fun_prop
    have h4 : Continuous (fun p : ℝ × ℝ => γθ p.1 p.2) := by simp only [γθ, rγθ]; fun_prop
    have h5 : Continuous (fun p : ℝ × ℝ => γsθ p.2) := by simp only [γsθ, rγsθ]; fun_prop
    exact ((h1.mul h3.continuousOn).mul h4.continuousOn).add (h2.mul h5.continuousOn)
  have h2π : (0 : ℝ) ≤ 2 * π := two_pi_pos.le
  have hA : ∀ θ ∈ uIcc 0 (2 * π), ∫ s in (0 : ℝ)..1, D s θ = g 1 θ - g 0 θ := by
    intro θ hθ
    rw [uIcc_of_le h2π] at hθ
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => g s θ) ?_ ?_
    · intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      exact dg θ hθ s hs
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      have hc : Continuous fun s : ℝ => (s, θ) := by fun_prop
      have hm : MapsTo (fun s : ℝ => (s, θ)) (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 (2 * π)) :=
        fun s hs => ⟨hs, hθ⟩
      have := hDc.comp hc.continuousOn hm
      exact this
  have he2 : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
    push_cast; simp [Complex.exp_two_pi_mul_I]
  have hB : ∀ s ∈ uIcc (0 : ℝ) 1, ∫ θ in (0)..(2 * π), D s θ = 0 := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => h s θ)]
    · have h1 : γ s (2 * π) = γ s 0 := by
        simp only [γ, rγ]
        rw [hper, he2]
      have h2 : γs (2 * π) = γs 0 := by
        simp only [γs, rγs]
        rw [hper, he2]
      simp only [h, h1, h2, sub_self]
    · intro θ hθ
      rw [uIcc_of_le h2π] at hθ
      exact dh s hs θ hθ
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le h2π]
      have hc : Continuous fun θ : ℝ => (s, θ) := by fun_prop
      have hm : MapsTo (fun θ : ℝ => (s, θ)) (Icc 0 (2 * π)) (Icc 0 1 ×ˢ Icc 0 (2 * π)) :=
        fun θ hθ => ⟨hs, hθ⟩
      have := hDc.comp hc.continuousOn hm
      exact this
  have hint : IntegrableOn (Function.uncurry fun θ s => D s θ)
      (uIoc 0 (2 * π) ×ˢ uIoc 0 1) := by
    rw [uIoc_of_le h2π, uIoc_of_le zero_le_one]
    have hm : MapsTo Prod.swap (Icc 0 (2 * π) ×ˢ Icc 0 1) (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * π)) :=
      fun p hp => ⟨hp.2, hp.1⟩
    have := hDc.comp continuous_swap.continuousOn hm
    exact (this.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hzero : ∫ θ in (0)..(2 * π), (g 1 θ - g 0 θ) = 0 := by
    rw [← intervalIntegral.integral_congr hA, intervalIntegral_intervalIntegral_swap hint,
      intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) hB]
    simp
  have hgi : ∀ s ∈ Icc (0 : ℝ) 1, IntervalIntegrable (g s) volume 0 (2 * π) := by
    intro s hs
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h2π]
    have h4 : Continuous (fun θ => γθ s θ) := by simp only [γθ, rγθ]; fun_prop
    exact (hGc.comp (hγc.comp (by fun_prop : Continuous fun θ : ℝ => (s, θ))).continuousOn
      (fun θ hθ => hγU s hs θ hθ)).mul h4.continuousOn
  rw [intervalIntegral.integral_sub (hgi 1 ⟨zero_le_one, le_rfl⟩)
    (hgi 0 ⟨le_rfl, zero_le_one⟩), sub_eq_zero] at hzero
  have e0 : ∀ θ, g 0 θ = G (ρ θ * Complex.exp (θ * Complex.I)) *
      ((ρ' θ + ρ θ * Complex.I) * Complex.exp (θ * Complex.I)) := by
    intro θ
    simp only [g, γ, γθ, rγ, rγθ]
    congr 2 <;> push_cast <;> ring
  have e1 : ∀ θ, g 1 θ = G (R * Complex.exp (θ * Complex.I)) *
      (R * Complex.I * Complex.exp (θ * Complex.I)) := by
    intro θ
    simp only [g, γ, γθ, rγ, rγθ]
    congr 2 <;> push_cast <;> ring
  simp only [e0, e1] at hzero
  exact hzero.symm

end

end MathlibExt.NumberTheory.SchinzelZassenhaus.HankelBound

/-! ### The square root of `∏ (1 - b X)` and its Laurent coefficients

The integer series `f` with `f² = ∏ (1 - b X)` and `f(0) = 1` has geometrically bounded
coefficients (a Catalan-number majorant), so near `0` it equals the principal square root
`sqrtProd B`. On a big circle the coefficients are then contour integrals.
-/

namespace MathlibExt.NumberTheory.SchinzelZassenhaus.HankelBound

section

open Finset

/-- Catalan numbers are at most `4 ^ n`. -/
private theorem catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n := by
  rw [catalan_eq_centralBinom_div]
  refine (Nat.div_le_self _ _).trans ?_
  rw [Nat.centralBinom, show 4 ^ n = 2 ^ (2 * n) by rw [pow_mul]; norm_num]
  exact Nat.choose_le_two_pow _ _

/-- Catalan numbers are positive. -/
private theorem one_le_catalan (n : ℕ) : 1 ≤ catalan n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [catalan_succ']
    calc 1 ≤ catalan 0 * catalan n := by rw [catalan_zero, one_mul]; exact ih
      _ ≤ _ := Finset.single_le_sum (f := fun ij : ℕ × ℕ => catalan ij.1 * catalan ij.2)
          (fun _ _ => Nat.zero_le _)
          (show ((0, n) : ℕ × ℕ) ∈ antidiagonal n by simp)

/-- If `a 0 = 1` and `a * a = q` with `‖q n‖ ≤ K ^ n`, then `‖a (n + 1)‖ ≤ K^(n+1) C_n`. -/
private theorem norm_coeff_le_catalan {a q : ℕ → ℂ} (ha0 : a 0 = 1)
    (hq : ∀ n, q n = ∑ p ∈ antidiagonal n, a p.1 * a p.2) {K : ℝ} (hK : 1 ≤ K)
    (hqK : ∀ n, ‖q n‖ ≤ K ^ n) : ∀ n, ‖a (n + 1)‖ ≤ K ^ (n + 1) * catalan n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | m
  · have h := hq 1
    rw [Finset.Nat.sum_antidiagonal_succ] at h
    simp only [ha0, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, one_mul, mul_one,
      zero_add] at h
    have h2 : a 1 = q 1 / 2 := by rw [h]; ring
    rw [h2, norm_div]
    simp only [Complex.norm_ofNat, catalan_zero, Nat.cast_one, mul_one, zero_add, pow_one]
    have := hqK 1
    rw [pow_one] at this
    linarith [norm_nonneg (q 1)]
  · have h := hq (m + 2)
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ'] at h
    simp only [ha0, one_mul, mul_one] at h
    set S := ∑ p ∈ antidiagonal m, a (p.1 + 1) * a (p.2 + 1) with hS
    have h2 : a (m + 1 + 1) = (q (m + 2) - S) / 2 := by rw [h]; ring
    have hSb : ‖S‖ ≤ K ^ (m + 2) * catalan (m + 1) := by
      rw [catalan_succ', Nat.cast_sum, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      have hp' : p.1 + p.2 = m := by simpa using hp
      rw [norm_mul]
      have h1 := ih p.1 (by omega)
      have h2 := ih p.2 (by omega)
      calc ‖a (p.1 + 1)‖ * ‖a (p.2 + 1)‖ ≤ (K ^ (p.1 + 1) * catalan p.1) *
            (K ^ (p.2 + 1) * catalan p.2) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = K ^ (m + 2) * ((catalan p.1 * catalan p.2 : ℕ) : ℝ) := by
            rw [show m + 2 = (p.1 + 1) + (p.2 + 1) by omega, pow_add]; push_cast; ring
    have hc : (1 : ℝ) ≤ catalan (m + 1) := by exact_mod_cast one_le_catalan _
    rw [h2, norm_div, Complex.norm_ofNat]
    have := hqK (m + 2)
    have hKp : 0 ≤ K ^ (m + 2) := by positivity
    calc ‖q (m + 2) - S‖ / 2 ≤ (‖q (m + 2)‖ + ‖S‖) / 2 := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (K ^ (m + 2) + K ^ (m + 2) * catalan (m + 1)) / 2 := by gcongr
      _ ≤ K ^ (m + 1 + 1) * catalan (m + 1) := by nlinarith

/-- A square root `a` of a series `q` with `‖q n‖ ≤ K ^ n` has `‖a n‖ ≤ (4K) ^ n`. -/
private theorem norm_coeff_le_geom {a q : ℕ → ℂ} (ha0 : a 0 = 1)
    (hq : ∀ n, q n = ∑ p ∈ antidiagonal n, a p.1 * a p.2) {K : ℝ} (hK : 1 ≤ K)
    (hqK : ∀ n, ‖q n‖ ≤ K ^ n) (n : ℕ) : ‖a n‖ ≤ (4 * K) ^ n := by
  rcases n with _ | n
  · simp [ha0]
  · refine (norm_coeff_le_catalan ha0 hq hK hqK n).trans ?_
    have hc : (catalan n : ℝ) ≤ 4 ^ n := by exact_mod_cast catalan_le_four_pow n
    rw [mul_pow]
    have hK0 : 0 ≤ K ^ (n + 1) := by positivity
    calc K ^ (n + 1) * (catalan n : ℝ) ≤ K ^ (n + 1) * 4 ^ n := by gcongr
      _ ≤ 4 ^ (n + 1) * K ^ (n + 1) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) hK0

end

section

open Finset Polynomial

/-- The coefficients of a polynomial with constant term `1` are bounded by `K ^ n`. -/
private theorem exists_coeff_bound {a : ℕ → ℂ} (ha0 : a 0 = 1) {P : ℂ[X]}
    (hP : ∀ n, P.coeff n = ∑ p ∈ antidiagonal n, a p.1 * a p.2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n, ‖P.coeff n‖ ≤ K ^ n := by
  have hs := Finset.sum_nonneg (s := range (P.natDegree + 1)) (fun i _ => norm_nonneg (P.coeff i))
  refine ⟨1 + ∑ i ∈ range (P.natDegree + 1), ‖P.coeff i‖, by linarith, fun n => ?_⟩
  rcases n with _ | n
  · simp [hP 0, ha0]
  by_cases hn : n + 1 ≤ P.natDegree
  · calc ‖P.coeff (n + 1)‖ ≤ ∑ i ∈ range (P.natDegree + 1), ‖P.coeff i‖ :=
          Finset.single_le_sum (f := fun i => ‖P.coeff i‖) (fun i _ => norm_nonneg _)
            (Finset.mem_range.2 (by omega))
      _ ≤ 1 + ∑ i ∈ range (P.natDegree + 1), ‖P.coeff i‖ := by linarith
      _ ≤ _ := le_self_pow₀ (by linarith) (by omega)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
    positivity

/-- Geometric coefficient bounds give absolute convergence on a small disk. -/
private theorem summable_norm_mul_pow {a : ℕ → ℂ} {K : ℝ} (hK : 1 ≤ K)
    (ha : ∀ n, ‖a n‖ ≤ (4 * K) ^ n) {w : ℂ} (hw : ‖w‖ < (4 * K)⁻¹) :
    Summable fun n => ‖a n * w ^ n‖ := by
  have hK0 : 0 < 4 * K := by linarith
  have hr : 4 * K * ‖w‖ < 1 :=
    calc 4 * K * ‖w‖ < 4 * K * (4 * K)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hK0.ne'
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (by positivity) hr)
  rw [norm_mul, norm_pow, mul_pow]
  gcongr
  exact ha n

/-- On a small disk the square of the power series `∑ a n wⁿ` is the polynomial `P`. -/
private theorem sq_tsum_eq_eval {a : ℕ → ℂ} {P : ℂ[X]}
    (hP : ∀ n, P.coeff n = ∑ p ∈ antidiagonal n, a p.1 * a p.2) {K : ℝ} (hK : 1 ≤ K)
    (ha : ∀ n, ‖a n‖ ≤ (4 * K) ^ n) {w : ℂ} (hw : ‖w‖ < (4 * K)⁻¹) :
    (∑' n, a n * w ^ n) ^ 2 = P.eval w := by
  have hs := summable_norm_mul_pow hK ha hw
  rw [sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
  have h1 : ∀ n, ∑ kl ∈ antidiagonal n, a kl.1 * w ^ kl.1 * (a kl.2 * w ^ kl.2) =
      P.coeff n * w ^ n := by
    intro n
    rw [hP n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = n := by simpa using hp
    rw [← hp', pow_add]; ring
  simp_rw [h1]
  rw [tsum_eq_sum (s := range (P.natDegree + 1)), Polynomial.eval_eq_sum_range]
  intro n hn
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn), zero_mul]

end

section

open Finset Polynomial

/-- The principal branch of `∏_{b ∈ B} (1 - b w) ^ (1 / 2)`, written with logarithms. -/
private noncomputable def sqrtProd (B : Multiset ℂ) (w : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * (B.map fun b => Complex.log (1 - b * w)).sum)

/-- A sum over a multiset of differentiable functions is differentiable. -/
private theorem differentiableAt_multiset_sum {ι : Type*} (s : Multiset ι) (g : ι → ℂ → ℂ) {x : ℂ}
    (h : ∀ i ∈ s, DifferentiableAt ℂ (g i) x) :
    DifferentiableAt ℂ (fun z => (s.map fun i => g i z).sum) x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h i (Multiset.mem_cons_self _ _)).add
      (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

/-- `sqrtProd B` is holomorphic where every `1 - b w` lies in the slit plane. -/
private theorem differentiableAt_sqrtProd (B : Multiset ℂ) {w : ℂ}
    (hw : ∀ b ∈ B, 1 - b * w ∈ Complex.slitPlane) : DifferentiableAt ℂ (sqrtProd B) w := by
  unfold sqrtProd
  refine ((differentiableAt_multiset_sum B _ fun b hb => ?_).const_mul _).cexp
  exact ((differentiableAt_const _).sub ((differentiableAt_const _).mul
    differentiableAt_id)).clog (hw b hb)

/-- `sqrtProd B w` squares to `∏ (1 - b w)`. -/
private theorem sqrtProd_sq (B : Multiset ℂ) {w : ℂ} (hw : ∀ b ∈ B, 1 - b * w ≠ 0) :
    sqrtProd B w ^ 2 = (B.map fun b => 1 - b * w).prod := by
  unfold sqrtProd
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [show (2 : ℂ) * (1 / 2 * (B.map fun b => Complex.log (1 - b * w)).sum) =
    (B.map fun b => Complex.log (1 - b * w)).sum by ring, Complex.exp_multiset_sum,
    Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun b hb => ?_)
  simp [Complex.exp_log (hw b hb)]

/-- `sqrtProd B 0 = 1`. -/
private theorem sqrtProd_zero (B : Multiset ℂ) : sqrtProd B 0 = 1 := by simp [sqrtProd]

/-- The power series `∑ a n wⁿ` stays within `1 / 3` of `1` for `‖w‖ ≤ 1 / (16 K)`. -/
private theorem norm_tsum_sub_one_le {a : ℕ → ℂ} (ha0 : a 0 = 1) {K : ℝ} (hK : 1 ≤ K)
    (ha : ∀ n, ‖a n‖ ≤ (4 * K) ^ n) {w : ℂ} (hw : ‖w‖ ≤ (16 * K)⁻¹) :
    ‖(∑' n, a n * w ^ n) - 1‖ ≤ 1 / 3 := by
  have hK0 : 0 < K := by linarith
  have hw' : ‖w‖ < (4 * K)⁻¹ := hw.trans_lt (by
    rw [inv_lt_inv₀ (by positivity) (by positivity)]; linarith)
  have hs := summable_norm_mul_pow hK ha hw'
  set r := 4 * K * ‖w‖ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 4 :=
    calc r ≤ 4 * K * (16 * K)⁻¹ := by rw [hr]; gcongr
      _ = 1 / 4 := by field_simp; ring
  rw [hs.of_norm.tsum_eq_zero_add, pow_zero, mul_one, ha0, add_sub_cancel_left]
  have hs1 : Summable fun n => ‖a (n + 1) * w ^ (n + 1)‖ := (summable_nat_add_iff 1).2 hs
  have hg : Summable fun n : ℕ => r * r ^ n :=
    (summable_geometric_of_lt_one hr0 (by linarith)).mul_left r
  calc ‖∑' n, a (n + 1) * w ^ (n + 1)‖ ≤ ∑' n, ‖a (n + 1) * w ^ (n + 1)‖ :=
        norm_tsum_le_tsum_norm hs1
    _ ≤ ∑' n : ℕ, r * r ^ n := by
        refine hs1.tsum_le_tsum (fun n => ?_) hg
        rw [norm_mul, norm_pow, ← pow_succ']
        rw [hr, mul_pow]
        gcongr
        exact ha _
    _ = r * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith)]
    _ ≤ 1 / 3 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
        linarith

end

section

open Finset Polynomial

/-- Near `0`, the principal square root `sqrtProd B` is the power series `∑ a n wⁿ` whose
square is `∏ (1 - b X)`. -/
private theorem exists_sqrtProd_eq_tsum {B : Multiset ℂ} {a : ℕ → ℂ} (ha0 : a 0 = 1)
    (hP : ∀ n, ((B.map fun b => (1 - Polynomial.C b * Polynomial.X : ℂ[X])).prod).coeff n =
      ∑ p ∈ antidiagonal n, a p.1 * a p.2) :
    ∃ K : ℝ, 1 ≤ K ∧ (∀ n, ‖a n‖ ≤ (4 * K) ^ n) ∧ ∃ ε > 0, ε ≤ (16 * K)⁻¹ ∧
      ∀ w : ℂ, ‖w‖ < ε → sqrtProd B w = ∑' n, a n * w ^ n := by
  set P := (B.map fun b => (1 - Polynomial.C b * Polynomial.X : ℂ[X])).prod with hPdef
  obtain ⟨K, hK, hqK⟩ := exists_coeff_bound ha0 hP
  have ha : ∀ n, ‖a n‖ ≤ (4 * K) ^ n := norm_coeff_le_geom ha0 (q := P.coeff) hP hK hqK
  have hcont : ContinuousAt (sqrtProd B) 0 :=
    (differentiableAt_sqrtProd B fun b _ => by simp [Complex.one_mem_slitPlane]).continuousAt
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hcont (1 / 2) (by norm_num)
  have hK0 : 0 < K := by linarith
  refine ⟨K, hK, ha, min δ (16 * K)⁻¹, lt_min hδ (by positivity), min_le_right _ _,
    fun w hw => ?_⟩
  have hw1 : ‖w‖ ≤ (16 * K)⁻¹ := (hw.trans_le (min_le_right _ _)).le
  have hw4 : ‖w‖ < (4 * K)⁻¹ := hw1.trans_lt (by
    rw [inv_lt_inv₀ (by positivity) (by positivity)]; linarith)
  set A := ∑' n, a n * w ^ n with hA
  have hA1 := norm_tsum_sub_one_le ha0 hK ha hw1
  have hA2 : A ^ 2 = (B.map fun b => 1 - b * w).prod := by
    rw [hA, sq_tsum_eq_eval hP hK ha hw4, hPdef, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun b _ => ?_
    simp
  have hne : ∀ b ∈ B, 1 - b * w ≠ 0 := by
    intro b hb h0
    have : A ^ 2 = 0 := by
      rw [hA2]; exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨b, hb, h0⟩)
    have hA0 : A = 0 := (pow_eq_zero_iff two_ne_zero).1 this
    rw [← hA, hA0, zero_sub, norm_neg, norm_one] at hA1
    norm_num at hA1
  have hΦ2 := sqrtProd_sq B hne
  have hΦ1 : ‖sqrtProd B w - 1‖ < 1 / 2 := by
    have := hδ' (x := w) (by simpa [dist_zero_right] using hw.trans_le (min_le_left _ _))
    rwa [dist_eq_norm, sqrtProd_zero] at this
  have hsum : sqrtProd B w + A ≠ 0 := by
    intro h0
    have h3 : (2 : ℂ) = -((sqrtProd B w - 1) + (A - 1)) := by linear_combination h0
    have h2 : ‖(2 : ℂ)‖ ≤ ‖sqrtProd B w - 1‖ + ‖A - 1‖ := by
      rw [h3, norm_neg]; exact norm_add_le _ _
    rw [← hA] at hA1
    norm_num at h2
    linarith
  have h4 : (sqrtProd B w - A) * (sqrtProd B w + A) = 0 := by
    have : (sqrtProd B w - A) * (sqrtProd B w + A) = sqrtProd B w ^ 2 - A ^ 2 := by ring
    rw [this, hΦ2, hA2, sub_self]
  rcases mul_eq_zero.1 h4 with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hsum

end

section

open Finset Real

/-- `∫₀^{2π} e^{imθ} dθ = 0` for a nonzero integer `m`. -/
private theorem integral_exp_int_mul (m : ℤ) (hm : m ≠ 0) :
    ∫ θ in (0)..(2 * π), Complex.exp (m * (θ * Complex.I)) = 0 := by
  have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
  have := integral_exp_mul_complex (a := 0) (b := 2 * π) hc
  simp only [show ∀ θ : ℝ, (m : ℂ) * (θ * Complex.I) = m * Complex.I * θ from
    fun θ => by ring]
  have h1 : Complex.exp (m * Complex.I * ((2 * π : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I m]; congr 1; push_cast; ring
  rw [this, h1]
  simp

/-- **Laurent coefficients on a big circle**: if `F(x) = ∑ a n x⁻ⁿ` on `|x| = R`, then
`∮ x^r F(x) dx = 2πi a (r + 1)`. -/
private theorem circle_moment {a : ℕ → ℂ} {K : ℝ} (hK : 1 ≤ K) (ha : ∀ n, ‖a n‖ ≤ (4 * K) ^ n)
    {R : ℝ} (hR : 8 * K ≤ R) {F : ℂ → ℂ}
    (hF : ∀ θ : ℝ, F (R * Complex.exp (θ * Complex.I)) =
      ∑' n, a n * ((R * Complex.exp (θ * Complex.I))⁻¹) ^ n) (r : ℕ) :
    ∫ θ in (0)..(2 * π), (R * Complex.exp (θ * Complex.I)) ^ r *
        F (R * Complex.exp (θ * Complex.I)) * (R * Complex.I * Complex.exp (θ * Complex.I)) =
      2 * π * Complex.I * a (r + 1) := by
  have hR0 : 0 < R := by linarith
  set x : ℝ → ℂ := fun θ => R * Complex.exp (θ * Complex.I) with hx
  have hxn : ∀ θ, ‖x θ‖ = R := fun θ => by
    simp [hx, Complex.norm_exp_ofReal_mul_I, abs_of_pos hR0]
  have hx0 : ∀ θ, x θ ≠ 0 := fun θ h => by
    have := hxn θ; rw [h, norm_zero] at this; linarith
  let term : ℕ → ℝ → ℂ := fun n θ => a n * x θ ^ (r + 1) * (x θ)⁻¹ ^ n * Complex.I
  have hterm : ∀ θ, x θ ^ r * F (x θ) * (R * Complex.I * Complex.exp (θ * Complex.I)) =
      ∑' n, term n θ := by
    intro θ
    rw [hF θ]
    simp only [term]
    rw [← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    simp only [hx]
    ring
  have hcont : ∀ n, Continuous (term n) := by
    intro n
    simp only [term, hx]
    refine Continuous.mul (Continuous.mul (by fun_prop) ?_) continuous_const
    exact (Continuous.inv₀ (by fun_prop) hx0).pow n
  let f : ℕ → C(ℝ, ℂ) := fun n => ⟨term n, hcont n⟩
  have hbound : ∀ n θ, ‖term n θ‖ ≤ R ^ (r + 1) * (1 / 2) ^ n := by
    intro n θ
    simp only [term]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, hxn, Complex.norm_I,
      mul_one]
    have h1 : ‖a n‖ * (R⁻¹) ^ n ≤ (1 / 2) ^ n := by
      calc ‖a n‖ * (R⁻¹) ^ n ≤ (4 * K) ^ n * (R⁻¹) ^ n := by gcongr; exact ha n
        _ = (4 * K / R) ^ n := by rw [← mul_pow, div_eq_mul_inv]
        _ ≤ (1 / 2) ^ n := by
          have h0 : 0 ≤ 4 * K / R := by
            have : 0 < K := by linarith
            positivity
          have h2 : 4 * K / R ≤ 1 / 2 := by rw [div_le_iff₀ hR0]; linarith
          exact pow_le_pow_left₀ h0 h2 n
    calc ‖a n‖ * R ^ (r + 1) * (R⁻¹) ^ n = R ^ (r + 1) * (‖a n‖ * (R⁻¹) ^ n) := by ring
      _ ≤ R ^ (r + 1) * (1 / 2) ^ n := by gcongr
  have hsum : Summable fun n => ‖(f n).restrict
      (⟨Set.uIcc 0 (2 * π), isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left
        (R ^ (r + 1)))
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun θ => ?_
    exact hbound n θ
  have hS := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hsum
  have hint : ∀ n, ∫ θ in (0)..(2 * π), f n θ =
      if n = r + 1 then 2 * π * Complex.I * a (r + 1) else 0 := by
    intro n
    change ∫ θ in (0)..(2 * π), term n θ = _
    split_ifs with hn
    · subst hn
      have : ∀ θ, term (r + 1) θ = Complex.I * a (r + 1) := fun θ => by
        simp only [term]
        rw [inv_pow, mul_assoc (a (r + 1)), mul_inv_cancel₀ (pow_ne_zero _ (hx0 θ))]
        ring
      simp only [this]
      rw [intervalIntegral.integral_const, Complex.real_smul]
      push_cast; ring
    · set m : ℤ := (r + 1 : ℤ) - n with hm
      have hm0 : m ≠ 0 := by omega
      have : ∀ θ : ℝ, term n θ = a n * Complex.I * (R : ℂ) ^ m *
          Complex.exp (m * (θ * Complex.I)) := by
        intro θ
        simp only [term]
        have h1 : x θ ^ (r + 1) * (x θ)⁻¹ ^ n = x θ ^ m := by
          rw [hm, zpow_sub₀ (hx0 θ), show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; ring,
            zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
        rw [mul_assoc (a n), h1, hx, mul_zpow, ← Complex.exp_int_mul]
        ring
      simp only [this]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul m hm0, mul_zero]
  have hS' := hS.tsum_eq
  simp only [hint] at hS'
  rw [tsum_ite_eq] at hS'
  rw [hS']
  refine intervalIntegral.integral_congr fun θ _ => ?_
  exact hterm θ

end

end MathlibExt.NumberTheory.SchinzelZassenhaus.HankelBound

namespace MathlibExt.NumberTheory.SchinzelZassenhaus
open Filter

namespace HankelBound

section

open Finset Real

/-- The absolute value of a Vandermonde determinant is `vandermondeAbs`. -/
private theorem norm_det_vandermonde {N : ℕ} (v : Fin N → ℂ) :
    ‖(Matrix.vandermonde v).det‖ = vandermondeAbs v := by
  rw [Matrix.det_vandermonde, norm_prod, vandermondeAbs, Finset.prod_filter,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_prod, ← Finset.prod_filter]
  exact Finset.prod_congr (by ext j; simp) fun j _ => norm_sub_rev _ _

/-- The coefficients of `∏ (1 - b X)` are those of the square of `f`. -/
private theorem coeff_prod_eq {B : Multiset ℂ} {f : PowerSeries ℤ}
    (hf : (PowerSeries.map (Int.castRingHom ℂ) f) ^ 2 =
      (B.map fun b => (1 - PowerSeries.C b * PowerSeries.X : PowerSeries ℂ)).prod) (n : ℕ) :
    ((B.map fun b => (1 - Polynomial.C b * Polynomial.X : Polynomial ℂ)).prod).coeff n =
      ∑ p ∈ antidiagonal n, ((PowerSeries.coeff p.1 f : ℤ) : ℂ) *
        ((PowerSeries.coeff p.2 f : ℤ) : ℂ) := by
  have h1 : ((((B.map fun b => (1 - Polynomial.C b * Polynomial.X : Polynomial ℂ)).prod :
      Polynomial ℂ) : PowerSeries ℂ)) =
      (B.map fun b => (1 - PowerSeries.C b * PowerSeries.X : PowerSeries ℂ)).prod := by
    have := map_multiset_prod (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
      (B.map fun b => (1 - Polynomial.C b * Polynomial.X : Polynomial ℂ))
    rw [Polynomial.coeToPowerSeries.ringHom_apply] at this
    rw [this, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun b _ => ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [← Polynomial.coeff_coe, h1, ← hf, sq, PowerSeries.coeff_mul]
  simp [PowerSeries.coeff_map]

/-- An integer of absolute value less than `1` is zero. -/
private theorem int_eq_zero_of_norm_lt {D : ℤ} (h : ‖(D : ℂ)‖ < 1) : D = 0 := by
  rw [Complex.norm_intCast] at h
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h)

/-- `q^{k(k-1)} C^k < 1` for all large `k` when `0 < q < 1`. -/
private theorem eventually_bound_lt_one {q C : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC : 0 ≤ C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, (q ^ (k * (k - 1) / 2)) ^ 2 * C ^ k < 1 := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (C + 1) by positivity) hq1
  refine ⟨j + 1, fun k hk => ?_⟩
  have h2 : (q ^ (k * (k - 1) / 2)) ^ 2 = (q ^ (k - 1)) ^ k := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    have : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (k - 1), by rw [hr]; ring⟩
      · exact ⟨k * r, by rw [hr]; simp; ring⟩
    rw [Nat.div_mul_cancel this, mul_comm]
  rw [h2, ← mul_pow]
  have hb : q ^ (k - 1) * C < 1 := by
    have h3 : q ^ (k - 1) ≤ q ^ j := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have h4 : q ^ j * (C + 1) < 1 := by
      rwa [lt_div_iff₀ (by positivity)] at hj
    nlinarith [pow_nonneg hq0.le (k - 1), pow_nonneg hq0.le j]
  exact pow_lt_one₀ (by positivity) hb (by omega)

end

end HankelBound

open Finset Real MeasureTheory HankelBound

/-- **Bertrandias' criterion** for the square root of $\prod_{b \in B} (1 - bX)$. Let $B$ be a
multiset of nonzero complex numbers and $f \in \mathbb{Z}[[X]]$ with $f(0) = 1$ and
$f^2 = \prod_{b \in B} (1 - bX)$ in $\mathbb{C}[[X]]$. Suppose there are $\delta > 0$, $0 < q < 1$
and $N_0$ such that for every $N \ge N_0$, all $z_0, \dots, z_{N-1} \in \mathbb{C}$ lying within
distance $\delta$ of the hedgehog $\bigcup_{b \in B} [0, b]$ satisfy
$\prod_{i < j} \lVert z_i - z_j \rVert \le q^{N(N-1)/2}$. Then for all sufficiently large $k$ the
Hankel determinant $\det (a_{i+j})_{0 \le i, j < k}$ of the sequence $(a_n)$, where $a_n$ is the
coefficient of $X^{n+1}$ in $f$, vanishes.

Source: V. Dimitrov, *A proof of the Schinzel–Zassenhaus conjecture on polynomials*,
arXiv:1912.12545v1, Section 4 (Theorem 4, Bertrandias's theorem, and the outline of its proof
through Kronecker's criterion); the source states rationality under a transfinite-diameter
hypothesis and does not state this Hankel-determinant form with the hypothesis on products of
pairwise distances. -/
theorem eventually_det_hankelFin_eq_zero (B : Multiset ℂ) (hB0 : ∀ b ∈ B, b ≠ 0)
    (f : PowerSeries ℤ) (hf0 : PowerSeries.constantCoeff f = 1)
    (hf : (PowerSeries.map (Int.castRingHom ℂ) f) ^ 2 =
      (B.map fun b => (1 - PowerSeries.C b * PowerSeries.X : PowerSeries ℂ)).prod)
    (hV : ∃ δ > 0, ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ z : Fin N → ℂ,
      (∀ i, Metric.infDist (z i) (hedgehog B.toFinset) ≤ δ) →
        vandermondeAbs z ≤ q ^ (N * (N - 1) / 2)) :
    ∀ᶠ k in atTop, (Matrix.hankelFin k fun n => PowerSeries.coeff (n + 1) f).det = 0 := by
  classical
  set a : ℕ → ℂ := fun n => ((PowerSeries.coeff n f : ℤ) : ℂ) with ha_def
  have ha0 : a 0 = 1 := by
    simp [ha_def, hf0]
  obtain ⟨K, hK, ha, ε, hε, -, hΦ⟩ := exists_sqrtProd_eq_tsum ha0 (coeff_prod_eq hf)
  obtain ⟨δ, hδ, q, hq0, hq1, N₀, hVN⟩ := hV
  obtain ⟨ρ, hρC, hper, ⟨M, hM⟩, havoid, hnear⟩ := exists_curve B hB0 hδ
  set Mb := ∑ b ∈ B.toFinset, ‖b‖ with hMb
  set R := max (8 * K) (max (ε⁻¹ + 1) (Mb + 1)) with hR
  have hR8 : 8 * K ≤ R := le_max_left _ _
  have hRε : ε⁻¹ < R :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right _ _))
  have hRb : ∀ b ∈ B, ‖b‖ < R := fun b hb => by
    have h1 : ‖b‖ ≤ Mb := Finset.single_le_sum (f := fun b => ‖b‖)
      (fun _ _ => norm_nonneg _) (Multiset.mem_toFinset.2 hb)
    have h2 : Mb + 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hR0 : 0 < R := by
    have : 0 < K := by linarith
    linarith
  set F : ℂ → ℂ := fun z => sqrtProd B z⁻¹ with hF
  have hFd : ∀ z ∈ goodSet B, DifferentiableAt ℂ F z := fun z hz =>
    (differentiableAt_sqrtProd B hz.2).comp z (differentiableAt_inv hz.1)
  have hρd : ∀ θ, HasDerivAt ρ (deriv ρ θ) θ := fun θ =>
    ((hρC.differentiable one_ne_zero) θ).hasDerivAt
  have hρ'c : Continuous (deriv ρ) := hρC.continuous_deriv le_rfl
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, rγ ρ R s θ ∈ goodSet B := by
    intro s hs θ
    have hρθ := (hM θ).1
    refine mem_goodSet_of (t := (1 - s) * ρ θ + s * R)
      (by nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 (min_le_left (ρ θ) R)),
        mul_nonneg hs.1 (sub_nonneg.2 (min_le_right (ρ θ) R)), lt_min hρθ hR0])
      fun b hb hbe => ?_
    have h1 := havoid θ b hb hbe
    have h2 := hRb b hb
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2)
        (sub_nonneg.2 (min_le_left (ρ θ - ‖b‖) (R - ‖b‖))),
      mul_nonneg hs.1 (sub_nonneg.2 (min_le_right (ρ θ - ‖b‖) (R - ‖b‖))),
      lt_min (sub_pos.2 h1) (sub_pos.2 h2)]
  have hmom : ∀ r : ℕ, ∫ θ in (0)..(2 * π),
      ((ρ θ : ℂ) * Complex.exp (θ * Complex.I)) ^ r *
        F ((ρ θ : ℂ) * Complex.exp (θ * Complex.I)) *
        ((deriv ρ θ + ρ θ * Complex.I) * Complex.exp (θ * Complex.I)) =
      2 * π * Complex.I * a (r + 1) := by
    intro r
    have hGd : DifferentiableOn ℂ (fun z => z ^ r * F z) (goodSet B) := fun z hz =>
      ((differentiableAt_pow r).mul (hFd z hz)).differentiableWithinAt
    have h1 := contour_deform (isOpen_goodSet B) hGd hρd hρ'c hper R
      (fun s hs θ _ => hmem s hs θ)
    have hFR : ∀ θ : ℝ, F (R * Complex.exp (θ * Complex.I)) =
        ∑' n, a n * ((R * Complex.exp (θ * Complex.I))⁻¹) ^ n := by
      intro θ
      apply hΦ
      rw [norm_inv, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hR0]
      exact (inv_lt_comm₀ hε hR0).1 hRε
    have h2 := circle_moment hK ha hR8 (F := F) hFR r
    exact h1.trans h2
  set x : ℝ → ℂ := fun θ => (ρ θ : ℂ) * Complex.exp (θ * Complex.I) with hx
  set φ : ℝ → ℂ := fun θ => F (x θ) *
    ((deriv ρ θ + ρ θ * Complex.I) * Complex.exp (θ * Complex.I)) / (2 * π * Complex.I)
    with hφ
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * π)) with hμ
  have hρc : Continuous ρ := hρC.continuous
  have hxc : Continuous x := by simp only [hx]; fun_prop
  have hxU : ∀ θ, x θ ∈ goodSet B := fun θ => by
    have := hmem 0 ⟨le_rfl, zero_le_one⟩ θ
    simpa [rγ] using this
  have hφc : Continuous φ := by
    refine Continuous.div_const (Continuous.mul ?_ (by fun_prop)) _
    exact continuous_iff_continuousAt.2 fun θ =>
      (hFd _ (hxU θ)).continuousAt.comp hxc.continuousAt
  have hφi : Integrable φ μ := (hφc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hxb : ∀ θ, ‖x θ‖ ≤ M := fun θ => by
    rw [hx, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hM θ).1]
    exact (hM θ).2
  have hmom' : ∀ r : ℕ, a (r + 1) = ∫ θ, x θ ^ r * φ θ ∂μ := by
    intro r
    have h2π : (2 * π * Complex.I) ≠ 0 := by simp [pi_ne_zero, Complex.I_ne_zero]
    rw [hμ, ← intervalIntegral.integral_of_le two_pi_pos.le]
    have : ∀ θ, x θ ^ r * φ θ = (x θ ^ r * F (x θ) *
        ((deriv ρ θ + ρ θ * Complex.I) * Complex.exp (θ * Complex.I))) /
          (2 * π * Complex.I) := fun θ => by simp only [hφ]; ring
    simp_rw [this]
    rw [intervalIntegral.integral_div, hmom r]
    field_simp
  set C := ∫ θ, ‖φ θ‖ ∂μ with hC
  have hC0 : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨k₀, hk₀⟩ := eventually_bound_lt_one hq0 hq1 hC0
  filter_upwards [eventually_ge_atTop (max N₀ k₀)] with k hk
  have hkN : N₀ ≤ k := le_of_max_le_left hk
  have hkk : k₀ ≤ k := le_of_max_le_right hk
  apply int_eq_zero_of_norm_lt
  have hcast : (((Matrix.hankelFin k fun n => PowerSeries.coeff (n + 1) f).det : ℤ) : ℂ) =
      (Matrix.of fun i j : Fin k => ∫ t, x t ^ ((i : ℕ) + j) * φ t ∂μ).det := by
    rw [show (((Matrix.hankelFin k fun n => PowerSeries.coeff (n + 1) f).det : ℤ) : ℂ) =
        Int.castRingHom ℂ (Matrix.hankelFin k fun n => PowerSeries.coeff (n + 1) f).det from rfl,
      RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.hankelFin_apply,
      Matrix.of_apply, eq_intCast]
    exact hmom' _
  rw [hcast]
  refine lt_of_le_of_lt (norm_det_moment_le k hxc.measurable hxb hφi
    (V := q ^ (k * (k - 1) / 2)) fun t => ?_) (hk₀ k hkk)
  rw [norm_det_vandermonde]
  exact hVN k hkN _ fun i => hnear (t i)

end MathlibExt.NumberTheory.SchinzelZassenhaus
