/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Expected gradient temporal-difference updates

With linear values `s ↦ ⟪φ s, θ⟫` and a distribution `d` of the states that is not the stationary
one of the evaluated policy, the expected update of temporal-difference learning,
`θ ← θ + α (b - A θ)`, can diverge for every step size. Gradient temporal-difference learning adds
a second vector of weights `w` and updates `θ ← θ + α Aᵀ w`, `w ← w + α (b - A θ - C w)`
(`gtdStep`). Here `A` (`tdOp`), its adjoint (`tdOpAdj`), `C` (`featureCov`) and `b` (`tdTarget`)
are the expected matrices of the updates, written as operators on a finite-dimensional real inner
product space.

## Main statements

* `gtd_converges_and_minimizes_mspbe`: if `C` is positive definite and `A` is injective, the
  expected updates converge geometrically to `(θ*, 0)`, where `A θ* = b`, for every small enough
  constant step; and `θ ↦ ⟪b - A θ, C⁻¹ (b - A θ)⟫` (`mspbe`) is nonnegative, vanishes exactly at
  `θ*`, and has gradient `-2 Aᵀ C⁻¹ (b - A θ)`.
* `td_diverges_gtd_converges`: two states and one feature where the expected temporal-difference
  update diverges for every step size while the gradient temporal-difference updates converge.

For a distribution `d`, the function `mspbe` is the squared `d`-weighted norm of the projection on
the linear values of the Bellman error of `θ` (not formalized).

## Proof

The proof of convergence is a Lyapunov argument for the errors `e = θ - θ*` and `w`, which move by
`(e, w) ↦ (e + α Aᵀ w, w - α (A e + C w))`. The function
`V(e, w) = ½ ‖e‖² + ½ ‖w‖² + c ⟪w, A e⟫` lies between `N / 4` and `3 N / 4`, `N = ‖e‖² + ‖w‖²`,
for small `c > 0`, and one step changes it by at most `-α μ N + α² M N`, because the first-order
term is `-⟪w, C w⟫ + c ‖Aᵀ w‖² - c ‖A e‖² - c ⟪C w, A e⟫`. With `σ ‖e‖² ≤ ‖A e‖²` and
`l ‖w‖² ≤ ⟪w, C w⟫`, obtained by compactness of the unit sphere, this gives
`V ← (1 - 2 α μ / 3) V` for small `α`.

## References

* R. S. Sutton, H. R. Maei, D. Precup, S. Bhatnagar, D. Silver, Cs. Szepesvári and E. Wiewiora,
  *Fast Gradient-Descent Methods for Temporal-Difference Learning with Linear Function
  Approximation*, International Conference on Machine Learning (ICML), 2009 (not read; unverified).
-/

@[expose] public section

open Finset Filter
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Cslib.Algorithms.Lean.MarkovDecision.GradientTemporalDifference

variable {S E : Type*} [Fintype S] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The expected updates -/

-- The temporal-difference direction of state `s`: `ψ s = φ s - γ ∑ y, P s y • φ y`.
@[nolint docBlame]
def tdDir (P : S → S → ℝ) (γ : ℝ) (φ : S → E) (s : S) : E :=
  φ s - γ • ∑ y, P s y • φ y

-- The map `A θ = ∑ s, d s ⟪ψ s, θ⟫ φ s` of expected temporal-difference updates.
@[nolint docBlame]
noncomputable def tdOp (P : S → S → ℝ) (γ : ℝ) (φ : S → E) (d : S → ℝ) : E →L[ℝ] E :=
  ∑ s, d s • (innerSL ℝ (tdDir P γ φ s)).smulRight (φ s)

-- Its adjoint `Aᵀ w = ∑ s, d s ⟪φ s, w⟫ ψ s`.
@[nolint docBlame]
noncomputable def tdOpAdj (P : S → S → ℝ) (γ : ℝ) (φ : S → E) (d : S → ℝ) : E →L[ℝ] E :=
  ∑ s, d s • (innerSL ℝ (φ s)).smulRight (tdDir P γ φ s)

-- The covariance of the features `C w = ∑ s, d s ⟪φ s, w⟫ φ s`.
@[nolint docBlame]
noncomputable def featureCov (φ : S → E) (d : S → ℝ) : E →L[ℝ] E :=
  ∑ s, d s • (innerSL ℝ (φ s)).smulRight (φ s)

-- The vector `b = ∑ s, d s r s φ s`.
@[nolint docBlame]
noncomputable def tdTarget (φ : S → E) (d r : S → ℝ) : E :=
  ∑ s, (d s * r s) • φ s

-- One expected gradient temporal-difference step: `θ ← θ + α Aᵀ w`, `w ← w + α (b - A θ - C w)`.
@[nolint docBlame]
noncomputable def gtdStep (P : S → S → ℝ) (γ : ℝ) (φ : S → E) (d r : S → ℝ) (α : ℝ)
    (z : E × E) : E × E :=
  (z.1 + α • tdOpAdj P γ φ d z.2,
    z.2 + α • (tdTarget φ d r - tdOp P γ φ d z.1 - featureCov φ d z.2))

-- One expected temporal-difference step: `θ ← θ + α (b - A θ)`.
@[nolint docBlame]
noncomputable def tdExpectedStep (P : S → S → ℝ) (γ : ℝ) (φ : S → E) (d r : S → ℝ) (α : ℝ)
    (θ : E) : E :=
  θ + α • (tdTarget φ d r - tdOp P γ φ d θ)

-- The objective `(b - A θ)ᵀ C⁻¹ (b - A θ)`.
@[nolint docBlame]
noncomputable def mspbe (P : S → S → ℝ) (γ : ℝ) (φ : S → E) (d r : S → ℝ) (θ : E) : ℝ :=
  ⟪tdTarget φ d r - tdOp P γ φ d θ, (featureCov φ d).inverse (tdTarget φ d r - tdOp P γ φ d θ)⟫

/-! ### Identities -/

-- `A θ` as a sum.
private theorem tdOp_apply (P : S → S → ℝ) (γ : ℝ) (φ : S → E) (d : S → ℝ) (θ : E) :
    tdOp P γ φ d θ = ∑ s, (d s * ⟪tdDir P γ φ s, θ⟫) • φ s := by
  simp [tdOp, mul_smul]

-- `Aᵀ w` as a sum.
private theorem tdOpAdj_apply (P : S → S → ℝ) (γ : ℝ) (φ : S → E) (d : S → ℝ) (w : E) :
    tdOpAdj P γ φ d w = ∑ s, (d s * ⟪φ s, w⟫) • tdDir P γ φ s := by
  simp [tdOpAdj, mul_smul]

-- `C w` as a sum.
private theorem featureCov_apply (φ : S → E) (d : S → ℝ) (w : E) :
    featureCov φ d w = ∑ s, (d s * ⟪φ s, w⟫) • φ s := by
  simp [featureCov, mul_smul]

-- `Aᵀ` is the adjoint of `A`.
private theorem inner_tdOpAdj (P : S → S → ℝ) (γ : ℝ) (φ : S → E) (d : S → ℝ) (e w : E) :
    ⟪tdOpAdj P γ φ d w, e⟫ = ⟪w, tdOp P γ φ d e⟫ := by
  rw [tdOpAdj_apply, tdOp_apply, sum_inner, inner_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, real_inner_comm w (φ s)]
  simp only [conj_trivial]
  ring

-- `C` is symmetric.
private theorem inner_featureCov_comm (φ : S → E) (d : S → ℝ) (v w : E) :
    ⟪featureCov φ d v, w⟫ = ⟪v, featureCov φ d w⟫ := by
  rw [featureCov_apply, featureCov_apply, sum_inner, inner_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, real_inner_comm v (φ s)]
  simp only [conj_trivial]
  ring

variable [FiniteDimensional ℝ E]

-- A continuous, `2`-homogeneous function positive off `0` is at least `λ ‖w‖²` for some `λ > 0`.
private theorem exists_pos_mul_sq_le (q : E → ℝ) (hq : Continuous q)
    (hhom : ∀ (t : ℝ) w, q (t • w) = t ^ 2 * q w) (hpos : ∀ w ≠ 0, 0 < q w) :
    ∃ l > 0, ∀ w, l * ‖w‖ ^ 2 ≤ q w := by
  by_cases hne : ∃ w : E, w ≠ 0
  · obtain ⟨w₁, hw₁⟩ := hne
    have hsph : (Metric.sphere (0 : E) 1).Nonempty :=
      ⟨‖w₁‖⁻¹ • w₁, by simp [norm_smul, hw₁]⟩
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hsph hq.continuousOn
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    refine ⟨q u, hpos u hu0, fun w ↦ ?_⟩
    by_cases hw : w = 0
    · subst hw
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      have := hhom 0 u
      simpa using this.ge
    · have hmem : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := by simp [norm_smul, hw]
      have h1 := hmin hmem
      have h2 : q w = ‖w‖ ^ 2 * q (‖w‖⁻¹ • w) := by
        rw [hhom, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_pow,
          one_mul]
      rw [h2, mul_comm]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  · push Not at hne
    refine ⟨1, one_pos, fun w ↦ ?_⟩
    rw [hne w, norm_zero]
    have := hhom 0 0
    simp at this ⊢
    linarith [this]

/-! ### The Lyapunov function -/

-- The Lyapunov function `V(e, w) = ½ ‖e‖² + ½ ‖w‖² + c ⟪w, A e⟫`.
private noncomputable def lyapV (A : E →L[ℝ] E) (c : ℝ) (e w : E) : ℝ :=
  ‖e‖ ^ 2 / 2 + ‖w‖ ^ 2 / 2 + c * ⟪w, A e⟫

omit [FiniteDimensional ℝ E] in
-- For `0 ≤ c` and `c a ≤ 1/2`, `V` lies between `N / 4` and `3 N / 4`, `N = ‖e‖² + ‖w‖²`.
private theorem lyapV_bounds {A : E →L[ℝ] E} {a c : ℝ} (ha : ∀ e, ‖A e‖ ≤ a * ‖e‖) (hc : 0 ≤ c)
    (hca : c * a ≤ 1 / 2) (e w : E) :
    (‖e‖ ^ 2 + ‖w‖ ^ 2) / 4 ≤ lyapV A c e w ∧ lyapV A c e w ≤ 3 * (‖e‖ ^ 2 + ‖w‖ ^ 2) / 4 := by
  have hX : |⟪w, A e⟫| ≤ a * (‖w‖ * ‖e‖) := by
    refine (abs_real_inner_le_norm w (A e)).trans ?_
    have := mul_le_mul_of_nonneg_left (ha e) (norm_nonneg w)
    linarith
  have hcX : c * |⟪w, A e⟫| ≤ (‖e‖ ^ 2 + ‖w‖ ^ 2) / 4 := by
    have h1 : c * |⟪w, A e⟫| ≤ c * (a * (‖w‖ * ‖e‖)) := mul_le_mul_of_nonneg_left hX hc
    have h2 : c * (a * (‖w‖ * ‖e‖)) ≤ 1 / 2 * (‖w‖ * ‖e‖) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hca (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith [sq_nonneg (‖w‖ - ‖e‖)]
  have hl := neg_abs_le ⟪w, A e⟫
  have hr := le_abs_self ⟪w, A e⟫
  simp only [lyapV]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl hc, mul_le_mul_of_nonneg_left hr hc]

omit [FiniteDimensional ℝ E] in
-- One step `(e, w) ↦ (e + α Aᵀ w, w - α (A e + C w))` changes `V` by at most
-- `-α μ N + α² M N`, with `μ = min (l / 2) (c σ / 2)` and `M = 3 (a² + κ²) / 2`.
private theorem lyapV_step {A At C : E →L[ℝ] E} (hadj : ∀ e w, ⟪At w, e⟫ = ⟪w, A e⟫)
    {a κ σ l c α : ℝ} (ha : ∀ e, ‖A e‖ ≤ a * ‖e‖) (hat : ∀ w, ‖At w‖ ≤ a * ‖w‖)
    (hk : ∀ w, ‖C w‖ ≤ κ * ‖w‖) (hσ : ∀ e, σ * ‖e‖ ^ 2 ≤ ‖A e‖ ^ 2)
    (hl : ∀ w, l * ‖w‖ ^ 2 ≤ ⟪w, C w⟫) (hc : 0 ≤ c)
    (hca : c * a ≤ 1 / 2) (hcl : c * (2 * a ^ 2 + κ ^ 2) ≤ l) (hα : 0 ≤ α) (e w : E) :
    lyapV A c (e + α • At w) (w - α • (A e + C w)) ≤ lyapV A c e w -
      α * min (l / 2) (c * σ / 2) * (‖e‖ ^ 2 + ‖w‖ ^ 2) +
      α ^ 2 * (3 * (a ^ 2 + κ ^ 2) / 2) * (‖e‖ ^ 2 + ‖w‖ ^ 2) := by
  set g := A e + C w
  set h := At w
  -- Expansions.
  have h1 : ‖e + α • h‖ ^ 2 = ‖e‖ ^ 2 + 2 * α * ⟪w, A e⟫ + α ^ 2 * ‖h‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm, hadj]
    ring
  have h2 : ‖w - α • g‖ ^ 2 =
      ‖w‖ ^ 2 - 2 * α * (⟪w, A e⟫ + ⟪w, C w⟫) + α ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      inner_add_right]
    ring
  have h3 : ⟪w - α • g, A (e + α • h)⟫ = ⟪w, A e⟫ + α * ‖h‖ ^ 2 -
      α * (‖A e‖ ^ 2 + ⟪C w, A e⟫) - α ^ 2 * ⟪g, A h⟫ := by
    have hh : ⟪w, A h⟫ = ‖h‖ ^ 2 := by rw [← hadj, real_inner_self_eq_norm_sq]
    have hg : ⟪g, A e⟫ = ‖A e‖ ^ 2 + ⟪C w, A e⟫ := by
      rw [inner_add_left, real_inner_self_eq_norm_sq]
    rw [map_add, map_smul, inner_sub_left, inner_add_right, inner_add_right, inner_smul_right,
      inner_smul_left, inner_smul_left, inner_smul_right, hh, hg]
    simp only [conj_trivial]
    ring
  -- Bounds, in terms of real numbers.
  have hX0 : ⟪w, C w⟫ ≥ l * ‖w‖ ^ 2 := hl w
  have hZ : -⟪C w, A e⟫ ≤ κ * ‖w‖ * ‖A e‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hk w) (norm_nonneg _)))
  have hhn : ‖h‖ ≤ a * ‖w‖ := hat w
  have hgn : ‖g‖ ≤ a * ‖e‖ + κ * ‖w‖ := (norm_add_le _ _).trans (add_le_add (ha e) (hk w))
  have hW : -⟪g, A h⟫ ≤ a * (‖g‖ * ‖h‖) := by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    have := mul_le_mul_of_nonneg_left (ha h) (norm_nonneg g)
    linarith
  have hAe := hσ e
  have hh2 : ‖h‖ ^ 2 ≤ a ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hhn 2
  have hg2 : ‖g‖ ^ 2 ≤ 2 * a ^ 2 * ‖e‖ ^ 2 + 2 * κ ^ 2 * ‖w‖ ^ 2 := by
    have h0 := pow_le_pow_left₀ (norm_nonneg _) hgn 2
    have h1' : (a * ‖e‖ + κ * ‖w‖) ^ 2 + (a * ‖e‖ - κ * ‖w‖) ^ 2 =
        2 * a ^ 2 * ‖e‖ ^ 2 + 2 * κ ^ 2 * ‖w‖ ^ 2 := by ring
    linarith [sq_nonneg (a * ‖e‖ - κ * ‖w‖)]
  -- The cross terms.
  have hZc : -(c * ⟪C w, A e⟫) ≤ c * (‖A e‖ ^ 2 / 2 + κ ^ 2 * ‖w‖ ^ 2 / 2) := by
    have h0 : κ * ‖w‖ * ‖A e‖ ≤ ‖A e‖ ^ 2 / 2 + κ ^ 2 * ‖w‖ ^ 2 / 2 := by
      have : (κ * ‖w‖ - ‖A e‖) ^ 2 = κ ^ 2 * ‖w‖ ^ 2 - 2 * (κ * ‖w‖ * ‖A e‖) + ‖A e‖ ^ 2 := by
        ring
      linarith [sq_nonneg (κ * ‖w‖ - ‖A e‖)]
    have := mul_le_mul_of_nonneg_left (hZ.trans h0) hc
    linarith
  have hWc : -(c * ⟪g, A h⟫) ≤ (‖g‖ ^ 2 + ‖h‖ ^ 2) / 4 := by
    have h0 := mul_le_mul_of_nonneg_left hW hc
    have h1' : c * (a * (‖g‖ * ‖h‖)) ≤ 1 / 2 * (‖g‖ * ‖h‖) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hca (mul_nonneg (norm_nonneg g) (norm_nonneg h))
    have h2' : (‖g‖ - ‖h‖) ^ 2 = ‖g‖ ^ 2 - 2 * (‖g‖ * ‖h‖) + ‖h‖ ^ 2 := by ring
    linarith [sq_nonneg (‖g‖ - ‖h‖)]
  -- The first-order term is at most `-μ N`.
  set μ := min (l / 2) (c * σ / 2)
  have hF : -⟪w, C w⟫ + c * ‖h‖ ^ 2 - c * (‖A e‖ ^ 2 + ⟪C w, A e⟫) ≤
      -μ * (‖e‖ ^ 2 + ‖w‖ ^ 2) := by
    have e1 : c * ‖h‖ ^ 2 ≤ c * (a ^ 2 * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hh2 hc
    have e4 := mul_le_mul_of_nonneg_left hAe hc
    have hm1 : μ * ‖w‖ ^ 2 ≤ l / 2 * ‖w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have hm2 : μ * ‖e‖ ^ 2 ≤ c * σ / 2 * ‖e‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have hcl' : c * (a ^ 2 * ‖w‖ ^ 2) + c * (κ ^ 2 * ‖w‖ ^ 2 / 2) ≤ l / 2 * ‖w‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hcl (sq_nonneg ‖w‖)
      nlinarith [this]
    have e5 : c * (σ * ‖e‖ ^ 2) = 2 * (c * σ / 2 * ‖e‖ ^ 2) := by ring
    have e6 : c * (‖A e‖ ^ 2 / 2 + κ ^ 2 * ‖w‖ ^ 2 / 2) =
        c * ‖A e‖ ^ 2 / 2 + c * (κ ^ 2 * ‖w‖ ^ 2 / 2) := by ring
    have e7 : c * (‖A e‖ ^ 2 + ⟪C w, A e⟫) = c * ‖A e‖ ^ 2 + c * ⟪C w, A e⟫ := by ring
    have e8 : l * ‖w‖ ^ 2 = 2 * (l / 2 * ‖w‖ ^ 2) := by ring
    rw [e7]
    linarith
  -- The second-order term is at most `M N`.
  have hQ : ‖h‖ ^ 2 / 2 + ‖g‖ ^ 2 / 2 - c * ⟪g, A h⟫ ≤
      3 * (a ^ 2 + κ ^ 2) / 2 * (‖e‖ ^ 2 + ‖w‖ ^ 2) := by
    have e1 : 0 ≤ κ ^ 2 * ‖e‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have e2 : 0 ≤ a ^ 2 * ‖w‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have e3 : 3 * (a ^ 2 + κ ^ 2) / 2 * (‖e‖ ^ 2 + ‖w‖ ^ 2) =
        3 / 2 * (a ^ 2 * ‖e‖ ^ 2) + 3 / 2 * (κ ^ 2 * ‖e‖ ^ 2) + 3 / 2 * (a ^ 2 * ‖w‖ ^ 2) +
          3 / 2 * (κ ^ 2 * ‖w‖ ^ 2) := by ring
    have e4 : 2 * a ^ 2 * ‖e‖ ^ 2 + 2 * κ ^ 2 * ‖w‖ ^ 2 =
        2 * (a ^ 2 * ‖e‖ ^ 2) + 2 * (κ ^ 2 * ‖w‖ ^ 2) := by ring
    linarith
  -- Assemble.
  have hexp : lyapV A c (e + α • h) (w - α • g) = lyapV A c e w +
      α * (-⟪w, C w⟫ + c * ‖h‖ ^ 2 - c * (‖A e‖ ^ 2 + ⟪C w, A e⟫)) +
      α ^ 2 * (‖h‖ ^ 2 / 2 + ‖g‖ ^ 2 / 2 - c * ⟪g, A h⟫) := by
    simp only [lyapV, h1, h2, h3]
    ring
  rw [hexp]
  have t1 := mul_le_mul_of_nonneg_left hF hα
  have t2 := mul_le_mul_of_nonneg_left hQ (sq_nonneg α)
  have e1 : α * (-μ * (‖e‖ ^ 2 + ‖w‖ ^ 2)) = -(α * μ * (‖e‖ ^ 2 + ‖w‖ ^ 2)) := by ring
  have e2 : α ^ 2 * (3 * (a ^ 2 + κ ^ 2) / 2 * (‖e‖ ^ 2 + ‖w‖ ^ 2)) =
      α ^ 2 * (3 * (a ^ 2 + κ ^ 2) / 2) * (‖e‖ ^ 2 + ‖w‖ ^ 2) := by ring
  linarith

omit [FiniteDimensional ℝ E] in
-- Geometric convergence of `(e, w) ↦ (e + α Aᵀ w, w - α (A e + C w))` for small steps, when
-- `σ ‖e‖² ≤ ‖A e‖²` and `l ‖w‖² ≤ ⟪w, C w⟫` with `σ, l > 0`.
private theorem exists_rate {A At C : E →L[ℝ] E} (hadj : ∀ e w, ⟪At w, e⟫ = ⟪w, A e⟫)
    {σ l : ℝ} (hσ0 : 0 < σ) (hl0 : 0 < l) (hσ : ∀ e, σ * ‖e‖ ^ 2 ≤ ‖A e‖ ^ 2)
    (hl : ∀ w, l * ‖w‖ ^ 2 ≤ ⟪w, C w⟫) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ z : ℕ → E × E,
      (∀ k, z (k + 1) = ((z k).1 + α • At (z k).2, (z k).2 - α • (A (z k).1 + C (z k).2))) →
      ∀ k, ‖(z k).1‖ ^ 2 + ‖(z k).2‖ ^ 2 ≤ 3 * ρ ^ k * (‖(z 0).1‖ ^ 2 + ‖(z 0).2‖ ^ 2) := by
  set a := ‖A‖ + ‖At‖ + 1
  set κ := ‖C‖
  have ha1 : 1 ≤ a := by have := norm_nonneg A; have := norm_nonneg At; linarith
  have ha : ∀ e, ‖A e‖ ≤ a * ‖e‖ := fun e ↦ (A.le_opNorm e).trans
    (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg At]) (norm_nonneg e))
  have hat : ∀ w, ‖At w‖ ≤ a * ‖w‖ := fun w ↦ (At.le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg A]) (norm_nonneg w))
  have hk : ∀ w, ‖C w‖ ≤ κ * ‖w‖ := fun w ↦ C.le_opNorm w
  have hD : 0 < 2 * a ^ 2 + κ ^ 2 := by positivity
  set c := min (1 / (2 * a)) (l / (2 * a ^ 2 + κ ^ 2))
  have hc0 : 0 < c := lt_min (by positivity) (div_pos hl0 hD)
  have hca : c * a ≤ 1 / 2 := by
    calc c * a ≤ 1 / (2 * a) * a :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      _ = 1 / 2 := by field_simp
  have hcl : c * (2 * a ^ 2 + κ ^ 2) ≤ l := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / (2 * a)) (l / (2 * a ^ 2 + κ ^ 2)))
      hD.le
    rwa [div_mul_cancel₀ _ hD.ne'] at this
  set μ := min (l / 2) (c * σ / 2)
  have hμ : 0 < μ := lt_min (by positivity) (by positivity)
  set M := 3 * (a ^ 2 + κ ^ 2) / 2
  have hM : 0 < M := by positivity
  refine ⟨min (μ / (2 * M)) (1 / μ), lt_min (by positivity) (by positivity), fun α hα hαle ↦ ?_⟩
  have hα1 : α * M ≤ μ / 2 := by
    calc α * M ≤ μ / (2 * M) * M :=
          mul_le_mul_of_nonneg_right (hαle.trans (min_le_left _ _)) hM.le
      _ = μ / 2 := by field_simp
  have hα2 : α * μ ≤ 1 := by
    calc α * μ ≤ 1 / μ * μ := mul_le_mul_of_nonneg_right (hαle.trans (min_le_right _ _)) hμ.le
      _ = 1 := by field_simp
  refine ⟨1 - 2 * (α * μ) / 3, by linarith, by nlinarith [mul_pos hα hμ], fun z hz k ↦ ?_⟩
  set ρ := 1 - 2 * (α * μ) / 3 with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith
  set N : ℕ → ℝ := fun k ↦ ‖(z k).1‖ ^ 2 + ‖(z k).2‖ ^ 2
  set V : ℕ → ℝ := fun k ↦ lyapV A c (z k).1 (z k).2
  have hVb : ∀ k, N k / 4 ≤ V k ∧ V k ≤ 3 * N k / 4 :=
    fun k ↦ lyapV_bounds ha hc0.le hca (z k).1 (z k).2
  have hstep : ∀ k, V (k + 1) ≤ ρ * V k := by
    intro k
    have h := lyapV_step hadj ha hat hk hσ hl hc0.le hca hcl hα.le (z k).1 (z k).2
    have hzk : V (k + 1) = lyapV A c ((z k).1 + α • At (z k).2)
        ((z k).2 - α • (A (z k).1 + C (z k).2)) := by simp only [V, hz k]
    rw [hzk]
    have hN0 : 0 ≤ N k := by positivity
    have e1 : α ^ 2 * M * N k ≤ α * μ / 2 * N k := by
      have : α ^ 2 * M = α * (α * M) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hN0
    have e2 := (hVb k).2
    have e3 : 0 ≤ α * μ := (mul_pos hα hμ).le
    have e4 := mul_le_mul_of_nonneg_left e2 e3
    change _ ≤ V k - α * μ * N k + α ^ 2 * M * N k at h
    have e5 : ρ * V k = V k - 2 / 3 * (α * μ * V k) := by rw [hρ]; ring
    have e6 : α * μ * (3 * N k / 4) = 3 / 4 * (α * μ * N k) := by ring
    have e7 : α * μ / 2 * N k = 1 / 2 * (α * μ * N k) := by ring
    rw [e5]
    linarith
  have hVk : ∀ k, V k ≤ ρ ^ k * V 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc V (k + 1) ≤ ρ * V k := hstep k
        _ ≤ ρ * (ρ ^ k * V 0) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (k + 1) * V 0 := by ring
  have h1 := (hVb k).1
  have h2 := (hVb 0).2
  have h3 := hVk k
  have hρk : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
  change N k ≤ 3 * ρ ^ k * N 0
  nlinarith [mul_le_mul_of_nonneg_left h2 hρk]

-- An injective `C` is inverted by `ContinuousLinearMap.inverse`: `C (C⁻¹ x) = x`.
private theorem apply_inverse_apply {C : E →L[ℝ] E} (hinj : Function.Injective C) (x : E) :
    C (C.inverse x) = x := by
  set e := (LinearEquiv.ofInjectiveEndo (C : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] E) = C := by ext y; rfl
  rw [← he, ContinuousLinearMap.inverse_equiv]
  simp

/-! ### The theorems -/

/-- **Expected gradient temporal-difference updates converge geometrically when the projected
Bellman equation has one solution.** Let $S$ be a finite set of states, $P(s, y)$ the transition
probabilities of the evaluated policy, $r(s)$ its rewards, $\gamma$ the discount, $\varphi(s)$
features in a finite-dimensional real inner product space $E$, and $d(s)$ the weights of a
distribution of states, not necessarily the stationary one; the statement holds for any real $P$,
$r$, $\gamma$ and $d$. Let $\psi(s) = \varphi(s) - \gamma \sum_y P(s, y) \varphi(y)$ and
$$A\theta = \sum_s d(s) \langle \psi(s), \theta \rangle \varphi(s), \quad
A^\top w = \sum_s d(s) \langle \varphi(s), w \rangle \psi(s), \quad
Cw = \sum_s d(s) \langle \varphi(s), w \rangle \varphi(s), \quad
b = \sum_s d(s) r(s) \varphi(s).$$
Assume that $C$ is positive definite, $\langle w, Cw \rangle > 0$ for $w \ne 0$, and that $A$ is
injective, that is, the projected Bellman equation $A\theta = b$ has at most one solution. The
expected updates with a step $\alpha$ are $\theta_{k+1} = \theta_k + \alpha A^\top w_k$ and
$w_{k+1} = w_k + \alpha (b - A\theta_k - Cw_k)$.

1. There is $\theta^*$ with $A\theta^* = b$.
2. There is $\alpha_0 > 0$ such that for every $0 < \alpha \le \alpha_0$ there are $0 \le \rho < 1$
   and $c$ with $\|\theta_k - \theta^*\|^2 + \|w_k\|^2 \le c \rho^k (\|\theta_0 - \theta^*\|^2 +
   \|w_0\|^2)$ for every start $(\theta_0, w_0)$ and every $k$.
3. The function $f(\theta) = \langle b - A\theta, C^{-1}(b - A\theta) \rangle$ is nonnegative and
   vanishes exactly at $\theta^*$.
4. The gradient of $f$ at $\theta$ is $-2A^\top u$ with $u = C^{-1}(b - A\theta)$, so the update of
   $\theta$ with $w = u$ is $\theta - (\alpha / 2) \nabla f(\theta)$.

Source: derived here. Background: R. S. Sutton, H. R. Maei, D. Precup, S. Bhatnagar, D. Silver, Cs.
Szepesvári and E. Wiewiora, *Fast Gradient-Descent Methods for Temporal-Difference Learning with
Linear Function Approximation*, International Conference on Machine Learning (ICML), 2009 (not
read; unverified). -/
theorem gtd_converges_and_minimizes_mspbe (P : S → S → ℝ) (γ : ℝ) (φ : S → E) (d r : S → ℝ)
    (hC : ∀ w ≠ 0, 0 < ⟪w, featureCov φ d w⟫) (hA : Function.Injective (tdOp P γ φ d)) :
    ∃ θs : E, tdOp P γ φ d θs = tdTarget φ d r ∧
      (∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → ∃ ρ c : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (θ₀ w₀ : E) (k : ℕ),
          ‖((gtdStep P γ φ d r α)^[k] (θ₀, w₀)).1 - θs‖ ^ 2 +
              ‖((gtdStep P γ φ d r α)^[k] (θ₀, w₀)).2‖ ^ 2 ≤
            c * ρ ^ k * (‖θ₀ - θs‖ ^ 2 + ‖w₀‖ ^ 2)) ∧
      (∀ θ, 0 ≤ mspbe P γ φ d r θ ∧ (mspbe P γ φ d r θ = 0 ↔ θ = θs)) ∧
      ∀ θ, HasGradientAt (mspbe P γ φ d r) (-(2 : ℝ) • tdOpAdj P γ φ d
        ((featureCov φ d).inverse (tdTarget φ d r - tdOp P γ φ d θ))) θ := by
  set A := tdOp P γ φ d
  set At := tdOpAdj P γ φ d
  set C := featureCov φ d
  set b := tdTarget φ d r
  -- The solution of `A θ = b`.
  obtain ⟨θs, hθs⟩ := (LinearMap.injective_iff_surjective (f := (A : E →ₗ[ℝ] E))).1 hA b
  change A θs = b at hθs
  -- Quantitative injectivity of `A` and positivity of `C`.
  obtain ⟨σ, hσ0, hσ⟩ := exists_pos_mul_sq_le (fun e ↦ ‖A e‖ ^ 2) (by fun_prop)
    (fun t e ↦ by simp [norm_smul, mul_pow])
    (fun e he ↦ by
      have : A e ≠ 0 := fun h ↦ he (hA (h.trans (map_zero A).symm))
      positivity)
  obtain ⟨l, hl0, hl⟩ := exists_pos_mul_sq_le (fun w ↦ ⟪w, C w⟫)
    (continuous_id.inner C.continuous)
    (fun t w ↦ by simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring)
    hC
  have hCinj : Function.Injective C := by
    intro v v' h
    by_contra hne
    have hv : v - v' ≠ 0 := sub_ne_zero.2 hne
    have := hC _ hv
    rw [map_sub, h, sub_self, inner_zero_right] at this
    exact lt_irrefl 0 this
  have hCC := apply_inverse_apply hCinj
  refine ⟨θs, hθs, ?_, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · -- Convergence, from the Lyapunov argument on the errors `(θ - θs, w)`.
    obtain ⟨α₀, hα₀, hrate⟩ := exists_rate (A := A) (At := At) (C := C)
      (inner_tdOpAdj P γ φ d) hσ0 hl0 hσ hl
    refine ⟨α₀, hα₀, fun α hα hαle ↦ ?_⟩
    obtain ⟨ρ, hρ0, hρ1, hz⟩ := hrate α hα hαle
    refine ⟨ρ, 3, hρ0, hρ1, fun θ₀ w₀ k ↦ ?_⟩
    have h := hz (fun k ↦ (((gtdStep P γ φ d r α)^[k] (θ₀, w₀)).1 - θs,
      ((gtdStep P γ φ d r α)^[k] (θ₀, w₀)).2)) (fun k ↦ ?_) k
    · simpa using h
    · simp only [Function.iterate_succ_apply', gtdStep, map_sub, hθs]
      ext
      · simp only
        abel
      · simp only [smul_sub, smul_add]
        abel
  · -- The objective is `⟪u, C u⟫` with `C u = b - A θ`.
    set u := C.inverse (b - A θ)
    have hm : mspbe P γ φ d r θ = ⟪u, C u⟫ := by
      change ⟪b - A θ, u⟫ = ⟪u, C u⟫
      rw [← hCC (b - A θ)]
      change ⟪C u, u⟫ = ⟪u, C u⟫
      exact real_inner_comm _ _
    have hlu := hl u
    have hnn : 0 ≤ mspbe P γ φ d r θ := hm ▸ le_trans (by positivity) hlu
    refine ⟨hnn, ⟨fun h0 ↦ ?_, fun h ↦ ?_⟩⟩
    · have hu : u = 0 := by
        have : l * ‖u‖ ^ 2 ≤ 0 := by rw [← hm, h0] at hlu; exact hlu
        have : ‖u‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖u‖]) (sq_nonneg _)
        simpa using this
      have hr : b - A θ = 0 := by rw [← hCC (b - A θ)]; change C u = 0; rw [hu, map_zero]
      exact hA (by rw [hθs]; exact (sub_eq_zero.1 hr).symm)
    · rw [hm]
      have : b - A θ = 0 := by rw [h, hθs, sub_self]
      have hu : u = 0 := by simp only [u, this, map_zero]
      rw [hu, inner_zero_left]
  · -- The gradient: differentiate `θ ↦ ⟪b - A θ, C⁻¹ (b - A θ)⟫`.
    rw [hasGradientAt_iff_hasFDerivAt]
    have hr : HasFDerivAt (fun θ ↦ b - A θ) (-A) θ :=
      ((hasFDerivAt_const b θ).sub A.hasFDerivAt).congr_fderiv (zero_sub _)
    have hg : HasFDerivAt (fun θ ↦ C.inverse (b - A θ)) (C.inverse.comp (-A)) θ :=
      C.inverse.hasFDerivAt.comp θ hr
    refine (hr.inner ℝ hg).congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, neg_apply]
    set u := C.inverse (b - A θ)
    have hsym : ⟪b - A θ, C.inverse (-A h)⟫ = ⟪u, -A h⟫ := by
      conv_lhs => rw [← hCC (b - A θ)]
      change ⟪C u, C.inverse (-A h)⟫ = _
      rw [inner_featureCov_comm, hCC]
    have e1 : ⟪-A h, u⟫ = -⟪u, A h⟫ := by rw [inner_neg_left, real_inner_comm]
    have e2 : ⟪u, -A h⟫ = -⟪u, A h⟫ := inner_neg_right _ _
    have e3 : ⟪-(2 : ℝ) • At u, h⟫ = -2 * ⟪u, A h⟫ := by
      rw [inner_smul_left, conj_trivial, inner_tdOpAdj]
    rw [hsym, e1, e2, e3]
    ring

/-! ### An example -/

-- Two states: state `0` moves to state `1`, which stays.
@[nolint docBlame]
def twoStateKernel : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![0, 1]]

-- One feature, `1` in state `0` and `2` in state `1`.
@[nolint docBlame]
def twoStateFeatures : Fin 2 → ℝ := ![1, 2]

-- The distribution of states concentrated on state `0`.
@[nolint docBlame]
def twoStateLaw : Fin 2 → ℝ := ![1, 0]

-- In the example, `A θ = (1 - 2 γ) θ`, `C w = w` and `b = r 0`.
private theorem twoState_ops (γ : ℝ) (r : Fin 2 → ℝ) :
    (∀ θ, tdOp twoStateKernel γ twoStateFeatures twoStateLaw θ = (1 - 2 * γ) * θ) ∧
    (∀ w, featureCov twoStateFeatures twoStateLaw w = w) ∧
    tdTarget twoStateFeatures twoStateLaw r = r 0 := by
  refine ⟨fun θ ↦ ?_, fun w ↦ ?_, ?_⟩
  · rw [tdOp_apply]
    simp [tdDir, twoStateKernel, twoStateFeatures, twoStateLaw, Fin.sum_univ_two,
      RCLike.inner_apply]
    ring
  · rw [featureCov_apply]
    simp [twoStateFeatures, twoStateLaw, Fin.sum_univ_two, RCLike.inner_apply]
  · simp [tdTarget, twoStateFeatures, twoStateLaw, Fin.sum_univ_two]

/-- **With two states and one feature, the expected temporal-difference update diverges for every
step size, while the gradient temporal-difference updates converge.** Consider two states, where
the first moves to the second and the second stays, one real feature $\varphi$ equal to $1$ in the
first state and $2$ in the second, the distribution of states concentrated on the first state, any
rewards $r$, and a discount $\gamma > 1/2$. The expected quantities of temporal-difference learning
are then the number $A = \varphi_1(\varphi_1 - \gamma\varphi_2)$, the second moment
$\varphi_1^2 = 1$ of the feature and $b = r_1 \varphi_1 = r_1$, where the index $1$ denotes the
first state. Let $\theta^* = r_1 / (1 - 2\gamma)$.

1. $A = 1 - 2\gamma < 0$.
2. For every step $\alpha > 0$ and every start $\theta_0 \ne \theta^*$, the expected
   temporal-difference iterates $\theta_{k+1} = \theta_k + \alpha (b - A\theta_k)$ satisfy
   $|\theta_k - \theta^*| \to \infty$.
3. There is $\alpha_0 > 0$ such that for every $0 < \alpha \le \alpha_0$ there are $0 \le \rho < 1$
   and $c$ such that the gradient temporal-difference iterates
   $\theta_{k+1} = \theta_k + \alpha A w_k$, $w_{k+1} = w_k + \alpha (b - A\theta_k - w_k)$ satisfy
   $|\theta_k - \theta^*|^2 + |w_k|^2 \le c \rho^k (|\theta_0 - \theta^*|^2 + |w_0|^2)$ for every
   start and every $k$.

Source: derived here. Background: R. S. Sutton, H. R. Maei, D. Precup, S. Bhatnagar, D. Silver, Cs.
Szepesvári and E. Wiewiora, *Fast Gradient-Descent Methods for Temporal-Difference Learning with
Linear Function Approximation*, International Conference on Machine Learning (ICML), 2009 (not
read; unverified). -/
theorem td_diverges_gtd_converges {γ : ℝ} (hγ : 1 / 2 < γ) (r : Fin 2 → ℝ) :
    (∀ θ, tdOp twoStateKernel γ twoStateFeatures twoStateLaw θ = (1 - 2 * γ) * θ) ∧
    (∀ α : ℝ, 0 < α → ∀ θ₀ : ℝ, θ₀ ≠ r 0 / (1 - 2 * γ) →
      Tendsto (fun k ↦ |(tdExpectedStep twoStateKernel γ twoStateFeatures twoStateLaw r α)^[k] θ₀ -
        r 0 / (1 - 2 * γ)|) atTop atTop) ∧
    (∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → ∃ ρ c : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (θ₀ w₀ : ℝ) (k : ℕ),
        ‖((gtdStep twoStateKernel γ twoStateFeatures twoStateLaw r α)^[k] (θ₀, w₀)).1 -
              r 0 / (1 - 2 * γ)‖ ^ 2 +
            ‖((gtdStep twoStateKernel γ twoStateFeatures twoStateLaw r α)^[k] (θ₀, w₀)).2‖ ^ 2 ≤
          c * ρ ^ k * (‖θ₀ - r 0 / (1 - 2 * γ)‖ ^ 2 + ‖w₀‖ ^ 2)) := by
  obtain ⟨hA, hC, hb⟩ := twoState_ops γ r
  have hne : 1 - 2 * γ ≠ 0 := by linarith
  set θs := r 0 / (1 - 2 * γ)
  have hθs : (1 - 2 * γ) * θs = r 0 := by simp only [θs]; field_simp
  refine ⟨hA, fun α hα θ₀ hθ₀ ↦ ?_, ?_⟩
  · -- Each step multiplies `θ - θs` by `1 + α (2 γ - 1) > 1`.
    have hstep : ∀ k, (tdExpectedStep twoStateKernel γ twoStateFeatures twoStateLaw r α)^[k] θ₀ -
        θs = (1 + α * (2 * γ - 1)) ^ k * (θ₀ - θs) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', tdExpectedStep, hA, hb, smul_eq_mul, pow_succ]
        set x := (tdExpectedStep twoStateKernel γ twoStateFeatures twoStateLaw r α)^[k] θ₀
        have : x = θs + (1 + α * (2 * γ - 1)) ^ k * (θ₀ - θs) := by linarith
        rw [this, ← hθs]
        ring
    simp only [hstep, abs_mul, abs_pow]
    have h1 : 1 < |1 + α * (2 * γ - 1)| := by
      rw [abs_of_pos (by nlinarith)]
      nlinarith
    exact (tendsto_pow_atTop_atTop_of_one_lt h1).atTop_mul_const
      (abs_pos.2 (sub_ne_zero.2 hθ₀))
  · -- The first theorem applies: `C = 1` and `A = 1 - 2 γ ≠ 0`.
    obtain ⟨θs', hθs', hconv, -⟩ := gtd_converges_and_minimizes_mspbe twoStateKernel γ
      twoStateFeatures twoStateLaw r
      (fun w hw ↦ by rw [hC, real_inner_self_eq_norm_sq]; positivity)
      (fun x y h ↦ by rw [hA, hA] at h; exact mul_left_cancel₀ hne h)
    have : θs' = θs := by
      rw [hA, hb] at hθs'
      exact mul_left_cancel₀ hne (hθs'.trans hθs.symm)
    rw [this] at hconv
    exact hconv

end Cslib.Algorithms.Lean.MarkovDecision.GradientTemporalDifference
