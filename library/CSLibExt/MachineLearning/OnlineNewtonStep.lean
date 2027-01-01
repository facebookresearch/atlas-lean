/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.LinearBandit.EllipticalPotential
public import CSLibExt.MachineLearning.OnlineNewtonPotential
public import MathlibExt.Analysis.Convex.ExpConcave
public import MathlibExt.Analysis.Convex.GeneralizedProjection
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Online Newton Step regret bound

This module states the regret bound for the Online Newton Step algorithm for
exp-concave losses (E. Hazan, *Introduction to Online Convex Optimization*,
2nd ed., arXiv:1909.05207v3, Chapter 4): Algorithm 12 (Online Newton Step),
Lemma 4.3 (exp-concave quadratic lower bound), the proof of Lemma 4.6
(explicit regret bound before the parameter choice), and Theorem 4.5 (tuned
form).

In the finite-dimensional real space of the given dimension, the decision set
is bounded and convex of diameter at most the stated bound, the
exp-concavity parameter is positive with exp-concave losses on the set, the
supplied directions satisfy the supporting inequality at each play with the
stated norm bound, and the plays form an Online Newton Step run. Both bounds
are on the cumulative regret against any point of the set. The explicit form
additionally assumes a positive step and initial precision satisfying both
step restrictions (twice the step at most the exp-concavity parameter, and
twice the step times the product of the two bounds at most one). The tuned
form instead assumes positive bounds and horizon at least four, with the two
parameter choices `γ = min (1 / (G * D)) α / 2` and
`ε = 1 / (γ ^ 2 * D ^ 2)` written out.

The algorithm maintains the Gram matrix `A t = ε • 1 + ∑ s < t, g s * (g s)ᵀ`
over the observed gradients and plays generalized projections of Newton steps:
round `0` plays the initial point in `K`, and round `t + 1` plays the
generalized projection of `x t - γ⁻¹ • (A (t + 1))⁻¹ * g t` onto `K` in the
`A (t + 1)`-norm. The generalized-projection API lives in
`MathlibExt.Analysis.Convex.GeneralizedProjection`.

Two regret forms are stated. The explicit bound is
`d / (2 * γ) * log (1 + T * G ^ 2 / ε) + γ * ε * D ^ 2 / 2` for general
positive `γ` and `ε`. The tuned form is `2 * (1 / α + G * D) * d * log T`,
with `γ = min (1 / (G * D)) α / 2`, `ε = 1 / (γ ^ 2 * D ^ 2)` and `4 ≤ T`.

## Main results

* `IsONSRun`: the Online Newton Step run predicate.
* `ons_regret_le`: the explicit regret bound.
* `ons_regret_le_hazan`: the tuned regret bound.
-/

@[expose] public section

open scoped InnerProductSpace
open scoped Matrix

namespace Cslib.MachineLearning.OnlineNewtonStep

open LinearBandit
open MathlibExt.Analysis.Convex.GeneralizedProjection

variable {ι : Type*} [Fintype ι]

private theorem toQuadraticForm'_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (w : ι → ℝ) :
    Matrix.toQuadraticForm' A w = w ⬝ᵥ (A *ᵥ w) := by
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']

variable [DecidableEq ι]

/-- An Online Newton Step run over `K` with step parameter `γ`, initial
precision `ε`, supplied directions `g` and plays `x`: the algebraic update
for supplied directions, with no positivity hypotheses. Round `0` plays the
initial point in `K`, and each round `t + 1` plays a generalized projection
onto `K`, for the quadratic objective of the post-update Gram matrix
`ε • 1 + ∑ s < t + 1, g s * (g s)ᵀ` (which includes the round-`t` direction),
of the Newton step `x t - γ⁻¹ • A⁻¹ * g t`. With zero initial precision
and every supplied direction zero, the quadratic objective is identically
zero, so every sequence inside the feasible set satisfies the predicate
for any step. For convex sets and positive parameters the matrices are
positive definite and it is Algorithm 12 of the book. -/
def IsONSRun (K : Set (EuclideanSpace ℝ ι)) (γ ε : ℝ)
    (g x : ℕ → EuclideanSpace ℝ ι) : Prop :=
  x 0 ∈ K ∧ ∀ t,
    IsGenProj K (ellipticalGram (ε • (1 : Matrix ι ι ℝ)) (fun s => WithLp.ofLp (g s)) (t + 1))
      (x t - γ⁻¹ • WithLp.toLp 2
        ((ellipticalGram (ε • (1 : Matrix ι ι ℝ)) (fun s => WithLp.ofLp (g s)) (t + 1))⁻¹ *ᵥ
          WithLp.ofLp (g t)))
      (x (t + 1))

private theorem inner_eq_dotProduct {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- Explicit Online Newton Step regret bound: cumulative regret against any
point of the set, from the pre-tuning inequality in the proof of Lemma 4.6
and the log-determinant estimate in the proof of Theorem 4.5 of E. Hazan,
*Introduction to Online Convex Optimization*, second edition.

In the finite-dimensional real space of the given dimension, the decision set
is bounded and convex of diameter at most the stated bound, the
exp-concavity parameter is positive with exp-concave losses on the set, the
supplied directions satisfy the supporting inequality at each play with the
stated norm bound, and the plays form an Online Newton Step run. The step
and the initial precision are positive and satisfy both step restrictions:
twice the step at most the exp-concavity parameter, and twice the step times
the product of the two bounds at most one. -/
theorem ons_regret_le {K : Set (EuclideanSpace ℝ ι)} {f : ℕ → EuclideanSpace ℝ ι → ℝ}
    {g x : ℕ → EuclideanSpace ℝ ι} {α γ ε G D : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hε : 0 < ε)
    (hexp : ∀ t, ConcaveOn ℝ K fun z => Real.exp (-(α * f t z)))
    (hKb : Bornology.IsBounded K) (hD : Metric.diam K ≤ D)
    (hsub : ∀ t, ∀ z ∈ K, f t (x t) + ⟪g t, z - x t⟫_ℝ ≤ f t z)
    (hG : ∀ t, ‖g t‖ ≤ G) (hγα : 2 * γ ≤ α) (hγGD : 2 * γ * (G * D) ≤ 1)
    (hrun : IsONSRun K γ ε g x) {u : EuclideanSpace ℝ ι} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
      (Fintype.card ι : ℝ) / (2 * γ) * Real.log (1 + (T : ℝ) * G ^ 2 / ε) +
        γ * ε * D ^ 2 / 2 := by
  have hmem t : x t ∈ K := t.casesOn hrun.1 fun n => (hrun.2 n).1
  have hA := ellipticalGram_posDef (Matrix.PosDef.one.smul hε) fun s => WithLp.ofLp (g s)
  obtain ⟨hlog1, hlog2⟩ := logDetPotential ε hε (fun s => WithLp.ofLp (g s)) T G fun t _ => by
    rw [← inner_eq_dotProduct, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    exact hG t
  set A := ellipticalGram (ε • (1 : Matrix ι ι ℝ)) (fun s => WithLp.ofLp (g s))
  have hround (t : ℕ) : f t (x t) - f t u ≤
      (γ / 2 * Matrix.toQuadraticForm' (A t) (WithLp.ofLp (x t - u)) -
        γ / 2 * Matrix.toQuadraticForm' (A (t + 1)) (WithLp.ofLp (x (t + 1) - u))) +
      (2 * γ)⁻¹ * (WithLp.ofLp (g t) ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ WithLp.ofLp (g t))) := by
    have hAt := hA (t + 1)
    set w := (A (t + 1))⁻¹ *ᵥ WithLp.ofLp (g t) with hw
    have hproj : IsGenProj K (A (t + 1)) (x t - γ⁻¹ • WithLp.toLp 2 w) (x (t + 1)) := hrun.2 t
    have hQ := mul_le_mul_of_nonneg_left
      (quadForm_le_of_isGenProj hAt.posSemidef (hexp 0).1 hproj hu) (half_pos hγ).le
    have hAw : A (t + 1) *ᵥ w = WithLp.ofLp (g t) := by
      rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAt.det_pos.ne'.isUnit,
        Matrix.one_mulVec]
    have hQw : Matrix.toQuadraticForm' (A (t + 1)) w = WithLp.ofLp (g t) ⬝ᵥ w := by
      rw [toQuadraticForm'_apply, hAw, dotProduct_comm]
    rw [sub_right_comm, quadForm_sub _ (transpose_eq_of_posSemidef hAt.posSemidef) _ (γ⁻¹ • _),
      quadForm_smul, WithLp.ofLp_toLp, hQw, WithLp.ofLp_smul, WithLp.ofLp_toLp, Matrix.mulVec_smul,
      dotProduct_smul, hAw, smul_eq_mul, dotProduct_comm _ (WithLp.ofLp (g t))] at hQ
    -- The rank-one update contributes exactly the square in the exp-concave loss bound.
    have hgram : Matrix.toQuadraticForm' (A (t + 1)) (WithLp.ofLp (x t - u)) =
        Matrix.toQuadraticForm' (A t) (WithLp.ofLp (x t - u)) +
          (WithLp.ofLp (g t) ⬝ᵥ WithLp.ofLp (x t - u)) ^ 2 := by
      rw [show A (t + 1) = A t + _ from ellipticalGram_succ _ _ t]
      simp only [toQuadraticForm'_apply, Matrix.add_mulVec, dotProduct_add,
        Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, sq,
        dotProduct_comm (WithLp.ofLp (g t))]
    have hloss := MathlibExt.Analysis.Convex.ExpConcave.quadratic_lower_bound hα
      (hexp t) hKb hD hu (hmem t) (hsub t) (hG t) hγα hγGD
    rw [← neg_sub, inner_neg_right, inner_eq_dotProduct, neg_sq] at hloss
    rw [hgram] at hQ
    field_simp at hQ ⊢
    linarith only [hQ, mul_le_mul_of_nonneg_left hloss hγ.le]
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => hround t
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun t =>
    γ / 2 * Matrix.toQuadraticForm' (A t) (WithLp.ofLp (x t - u))), ← Finset.mul_sum] at hsum
  have h0 : γ / 2 * Matrix.toQuadraticForm' (A 0) (WithLp.ofLp (x 0 - u)) ≤ γ * ε * D ^ 2 / 2 := by
    have hdist : ‖x 0 - u‖ ≤ D := by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hKb (hmem 0) hu).trans hD
    rw [show A 0 = _ from ellipticalGram_zero _ _, toQuadraticForm'_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, ← inner_eq_dotProduct, real_inner_self_eq_norm_sq,
      smul_eq_mul]
    nlinarith only [mul_pos hγ hε, pow_le_pow_left₀ (norm_nonneg _) hdist 2]
  have hTnn := mul_nonneg (half_pos hγ).le (quadForm_nonneg (hA T).posSemidef (x T - u))
  have hlog := mul_le_mul_of_nonneg_left (hlog1.trans hlog2) (by positivity : 0 ≤ (2 * γ)⁻¹)
  rw [div_mul_eq_mul_div, div_eq_inv_mul, add_comm]
  exact hsum.trans (add_le_add ((sub_le_self _ hTnn).trans h0) hlog)

/-- Tuned Online Newton Step regret bound (Theorem 4.5), with the parameter
choices `γ = min (1 / (G * D)) α / 2` and `ε = 1 / (γ ^ 2 * D ^ 2)` written
out: cumulative regret against any point of the set.

In the finite-dimensional real space of the given dimension, the decision set
is bounded and convex of diameter at most the stated bound, the
exp-concavity parameter is positive with exp-concave losses on the set, the
supplied directions satisfy the supporting inequality at each play with the
stated norm bound, and the plays form an Online Newton Step run. Both bounds
are positive and the horizon is at least four. -/
theorem ons_regret_le_hazan {K : Set (EuclideanSpace ℝ ι)} {f : ℕ → EuclideanSpace ℝ ι → ℝ}
    {g x : ℕ → EuclideanSpace ℝ ι} {α G D : ℝ}
    (hα : 0 < α) (hG0 : 0 < G) (hD0 : 0 < D)
    (hexp : ∀ t, ConcaveOn ℝ K fun z => Real.exp (-(α * f t z)))
    (hKb : Bornology.IsBounded K) (hD : Metric.diam K ≤ D)
    (hsub : ∀ t, ∀ z ∈ K, f t (x t) + ⟪g t, z - x t⟫_ℝ ≤ f t z)
    (hG : ∀ t, ‖g t‖ ≤ G)
    (hrun : IsONSRun K (min (1 / (G * D)) α / 2)
      (1 / ((min (1 / (G * D)) α / 2) ^ 2 * D ^ 2)) g x)
    {u : EuclideanSpace ℝ ι} (hu : u ∈ K) {T : ℕ} (hT : 4 ≤ T) :
    ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
      2 * (1 / α + G * D) * Fintype.card ι * Real.log T := by
  have hGD : 0 < G * D := mul_pos hG0 hD0
  have hm : 0 < min (1 / (G * D)) α := lt_min (by positivity) hα
  have hkey : 1 / min (1 / (G * D)) α ≤ 1 / α + G * D := by
    rcases min_choice (1 / (G * D)) α with h | h <;> rw [h]
    · rw [one_div_one_div]
      exact le_add_of_nonneg_left (by positivity)
    · exact le_add_of_nonneg_right hGD.le
  have hmα := min_le_right (1 / (G * D)) α
  have hmGD : min (1 / (G * D)) α * (G * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hGD.le).trans_eq (one_div_mul_cancel hGD.ne')
  set m : ℝ := min (1 / (G * D)) α
  have hreg := ons_regret_le hα (half_pos hm) (by positivity) hexp hKb hD hsub hG
    (by linarith only [hmα]) (by linarith only [hmGD]) hrun hu T
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim _ u]
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hT4 : (4 : ℝ) ≤ T := by exact_mod_cast hT
  rw [show (Fintype.card ι : ℝ) / (2 * (m / 2)) = Fintype.card ι * (1 / m) by field_simp,
    show (T : ℝ) * G ^ 2 / (1 / ((m / 2) ^ 2 * D ^ 2)) = T * (m * (G * D)) ^ 2 / 4 by
      field_simp; ring,
    show m / 2 * (1 / ((m / 2) ^ 2 * D ^ 2)) * D ^ 2 / 2 = 1 / m by field_simp] at hreg
  have hlogT : 1 ≤ Real.log T :=
    (Real.le_log_iff_exp_le (by linarith only [hT4])).2
      (by linarith only [Real.exp_one_lt_three, hT4])
  have hlogle : Real.log (1 + T * (m * (G * D)) ^ 2 / 4) ≤ Real.log T := by
    apply Real.log_le_log (by positivity)
    have hsq := pow_le_one₀ (by positivity) hmGD (n := 2)
    linarith only [hT4, mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ T)]
  calc ∑ t ∈ Finset.range T, (f t (x t) - f t u)
      ≤ Fintype.card ι * (1 / α + G * D) * Real.log T +
          (1 / α + G * D) * (Fintype.card ι * Real.log T) := by
        refine hreg.trans (add_le_add ?_ ?_)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hkey (by positivity)) hlogle
            (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by positivity)
        · exact hkey.trans (le_mul_of_one_le_right (by positivity)
            (one_le_mul_of_one_le_of_one_le hd hlogT))
    _ = _ := by ring

end Cslib.MachineLearning.OnlineNewtonStep
