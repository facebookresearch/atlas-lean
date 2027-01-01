/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.BanditConvexOptimization
import MathlibExt.Analysis.InnerProductSpace.ConvexProjection
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# Tests for online gradient descent when only the value of the loss is observed

* `linear_loss`: linear losses `x ↦ ⟪a, x⟫` satisfy the hypotheses with `β = 0`, and the bound of
  item 1 is then `D² / (2η) + η n d² F² / (2δ²)`.
* `tuned_numeric`: in dimension one, with `n = 16` rounds, `D = F = β = 1`, the tuned probe size is
  `1`, the tuned step size is `1 / 4`, and the expected regret is at most `16`.
* No round, or no coordinate: the average over the sequences of probes is `0`.
* `zero_diameter`: in dimension one, with `n = 16`, `K = {0}`, the losses `x² / 2` and `F = β = 1`,
  the tuned probe size is `1`, the tuned step size is `0`, and the expected regret is exactly `8`,
  the value of the tuned bound.
-/

open Finset Cslib.MachineLearning.BanditConvexOptimization
open scoped NNReal

namespace CSLibExtTest.MachineLearning.BanditConvexOptimization

-- The gradient of a linear form is its vector.
theorem gradient_inner {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    gradient (fun x : EuclideanSpace ℝ (Fin d) => inner ℝ a x) = fun _ => a := by
  funext x
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) a = innerSL ℝ a := by
    ext v
    simp
  rw [h]
  exact (innerSL ℝ a).hasFDerivAt

-- Linear losses: the term in `β` vanishes.
theorem linear_loss {d n : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsClosed K) (hKv : Convex ℝ K) {D : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (a : EuclideanSpace ℝ (Fin d)) {x₀ xs : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ K)
    (hxs : xs ∈ K) {F δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hF : ∀ x ∈ K, ∀ c, |inner ℝ a (x + δ • probe c)| ≤ F) :
    (∑ ω : Fin n → Fin d × Bool, ∑ t : Fin n,
      (inner ℝ a (banditIter K (fun (_ : Fin n) _ x => inner ℝ a x) δ η x₀ ω t +
        δ • probe (ω t)) - inner ℝ a xs)) / (2 * d : ℝ) ^ n ≤
      D ^ 2 / (2 * η) + η * n * d ^ 2 * F ^ 2 / (2 * δ ^ 2) := by
  have h := (bandit_gradient_descent (n := n) (β := 0) hKc hKv hD
    (f := fun _ _ x => inner ℝ a x) (fun _ _ _ _ => rfl)
    (fun _ _ => (innerₗ (EuclideanSpace ℝ (Fin d)) a).convexOn convex_univ)
    (fun _ _ => (innerSL ℝ a).differentiable)
    (fun _ _ => by rw [gradient_inner]; exact LipschitzWith.const' a) hx₀ hxs).1 δ η hδ hη
    (fun _ _ x hx c => hF x hx c)
  simpa using h

-- `16 ^ (1/4) = 2` and `16 ^ (3/4) = 8`.
theorem sixteen_rpow (r : ℝ) : (16 : ℝ) ^ r = 2 ^ (4 * r) := by
  rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]

-- In dimension one, over `16` rounds, with `D = F = β = 1`: the tuned probe size is `1`, the tuned
-- step size is `1 / 4`, and the expected regret is at most `8 + 8 = 16`.
theorem tuned_numeric {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hKc : IsClosed K) (hKv : Convex ℝ K) (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ 1)
    {f : Fin 16 → (Fin 16 → Fin 1 × Bool) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hadapt : ∀ t ω ω', (∀ s, s < t → ω s = ω' s) → f t ω = f t ω')
    (hconv : ∀ t ω, ConvexOn ℝ Set.univ (f t ω)) (hdiff : ∀ t ω, Differentiable ℝ (f t ω))
    (hsmooth : ∀ t ω, LipschitzWith 1 (gradient (f t ω))) {x₀ xs : EuclideanSpace ℝ (Fin 1)}
    (hx₀ : x₀ ∈ K) (hxs : xs ∈ K)
    (hF : ∀ t ω, ∀ x ∈ K, ∀ c, |f t ω (x + (1 : ℝ) • probe c)| ≤ 1) :
    (∑ ω, ∑ t, (f t ω (banditIter K f 1 (1 / 4) x₀ ω t + (1 : ℝ) • probe (ω t)) - f t ω xs)) /
        (2 * 1 : ℝ) ^ 16 ≤ 16 := by
  have h2 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by rw [sixteen_rpow]; norm_num
  have h8 : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by rw [sixteen_rpow]; norm_num
  have hs16 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := (bandit_gradient_descent (d := 1) (n := 16) (β := 1) hKc hKv hD hadapt hconv
    hdiff hsmooth hx₀ hxs).2 one_pos one_pos 1 (1 / 4)
    (by push_cast; rw [h2]; norm_num) (by push_cast; rw [hs16]; norm_num) hF
  norm_num [h8, hs16] at h ⊢
  linarith

/-! ### Degenerate cases -/

-- No round: the sum of the regrets is empty.
example {d : ℕ} (G : (Fin 0 → Fin d × Bool) → Fin 0 → ℝ) :
    (∑ ω, ∑ t, G ω t) / (2 * d : ℝ) ^ 0 = 0 := by simp

-- No coordinate and one round: there is no sequence of probes, and the quotient is `0 / 0 = 0`.
example (G : (Fin 1 → Fin 0 × Bool) → Fin 1 → ℝ) :
    (∑ ω, ∑ t, G ω t) / (2 * (0 : ℕ) : ℝ) ^ 1 = 0 := by simp

-- The losses `x² / 2`.
private noncomputable def halfSq (_ : Fin 16) (_ : Fin 16 → Fin 1 × Bool)
    (x : EuclideanSpace ℝ (Fin 1)) : ℝ := ‖x‖ ^ 2 / 2

private theorem gradient_halfSq (t : Fin 16) (ω : Fin 16 → Fin 1 × Bool) :
    (∀ x, HasGradientAt (halfSq t ω) x x) ∧ gradient (halfSq t ω) = id := by
  have h : ∀ x, HasGradientAt (halfSq t ω) x x := fun x => by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp only [halfSq]
      ring
    · ext v
      simp
  exact ⟨h, funext fun x => (h x).gradient⟩

private theorem norm_probe_one (c : Fin 1 × Bool) : ‖(probe c : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
  have h1 : ‖EuclideanSpace.single c.1 (1 : ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Subsingleton.elim c.1 0]
  rw [probe, norm_smul, h1]
  cases c.2 <;> simp

-- With `K = {0}` the iterates stay at `0`.
private theorem banditIter_singleton (ω : Fin 16 → Fin 1 × Bool) :
    ∀ t, banditIter {0} halfSq 1 0 0 ω t = 0
  | 0 => rfl
  | _ + 1 => Set.mem_singleton_iff.1
      (MathlibExt.Analysis.InnerProductSpace.ConvexProjection.convexProjection_mem
        (Set.singleton_nonempty 0) isClosed_singleton.isComplete (convex_singleton 0) _)

-- One point, `16` rounds, the losses `x² / 2`: the learner pays `1 / 2` in each round for its
-- probe, so the expected regret is `8`.
theorem zero_diameter :
    (∑ ω, ∑ t, (halfSq t ω (banditIter {0} halfSq 1 0 0 ω t + (1 : ℝ) • probe (ω t)) -
      halfSq t ω 0)) / (2 * (1 : ℕ) : ℝ) ^ 16 = 8 := by
  simp only [banditIter_singleton, halfSq, zero_add, one_smul, norm_probe_one]
  norm_num [Finset.sum_const, Finset.card_univ, Fintype.card_prod]

-- The hypotheses of the tuned bound hold for this problem with `D = 0`, and its value is `8`.
example : (∑ ω, ∑ t, (halfSq t ω (banditIter {0} halfSq 1 0 0 ω t + (1 : ℝ) • probe (ω t)) -
    halfSq t ω 0)) / (2 * (1 : ℕ) : ℝ) ^ 16 ≤ 8 := by
  have hs16 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by rw [sixteen_rpow]; norm_num
  have h := (bandit_gradient_descent (d := 1) (n := 16) (β := 1) (K := {0}) (D := 0)
    (f := halfSq) (x₀ := 0) (xs := 0) (F := 1) isClosed_singleton (convex_singleton 0)
    (by simp) (fun _ _ _ _ => rfl)
    (fun _ _ => by
      have h := ConvexOn.pow (convexOn_univ_norm (E := EuclideanSpace ℝ (Fin 1)))
        (fun x _ => norm_nonneg x) 2
      refine (h.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).congr fun x _ => ?_
      simp only [halfSq, smul_eq_mul, Pi.pow_apply]
      ring)
    (fun t ω x => ((gradient_halfSq t ω).1 x).differentiableAt)
    (fun t ω => by rw [(gradient_halfSq t ω).2]; exact LipschitzWith.id)
    (Set.mem_singleton 0) (Set.mem_singleton 0)).2 one_pos one_pos 1 0
    (by push_cast; rw [h2]; norm_num) (by simp)
    (fun t ω x hx c => by
      rw [Set.mem_singleton_iff.1 hx]
      simp only [halfSq, zero_add, one_smul, norm_probe_one]
      norm_num)
  norm_num [hs16] at h ⊢
  linarith

end CSLibExtTest.MachineLearning.BanditConvexOptimization
