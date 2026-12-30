/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ScaleInvariantWeightDecay
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for weight decay on losses invariant under scaling

* The loss $f(w) = \langle e, w\rangle^2 / \|w\|^2$ on a real Hilbert space, for a vector $e$: it is
  invariant under positive scaling and differentiable at every $w \ne 0$, so its gradient satisfies
  the hypotheses; at every $w \ne 0$ the gradient is orthogonal to $w$ and scales as
  $\nabla f(cw) = c^{-1} \nabla f(w)$ for $c > 0$.
* For this loss and $w_0 \ne 0$, runs defined by recursion: gradient descent with weight decay
  $\lambda$ and step $\eta$, $\eta\lambda < 1$, is $(1 - \eta\lambda)^t$ times gradient descent with
  the steps $\eta(1 - \eta\lambda)^{-2t-1}$; gradient descent from $c w_0$ with the steps $c^2\eta$
  is $c$ times gradient descent from $w_0$ with the step $\eta$, for $c > 0$; and the squared norm
  with weight decay follows its recursion.
* The scalar recursion with $b = 9/16$ and $c = 1/4$ (from $\eta = \lambda = 1/2$ and $G = 1$),
  defined by recursion from $r_0 = 1$: $r_t \to 2/\sqrt 7$ and $\eta / r_t \to \sqrt 7 / 4$.
* For $0 < \eta\lambda < 2$ and $\eta, G > 0$, the fixed point of the recursion with
  $b = (1 - \eta\lambda)^2$ and $c = \eta^2 G^2$:
  $\sqrt{\eta^2 G^2 / (1 - (1 - \eta\lambda)^2)} = \eta G / \sqrt{\eta\lambda(2 - \eta\lambda)}$,
  and $\eta$ divided by it is $\sqrt{\eta\lambda(2 - \eta\lambda)}/G$.

The examples assume only the conditions on $w$, $w_0$, $c$, $\eta$, $\lambda$ and $G$ named above;
every other hypothesis is proved.
-/

namespace Cslib.MachineLearning.ScaleInvariantWeightDecay

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- `⟨e, w⟩² / ‖w‖²`: the squared cosine of the angle between `e` and `w`, times `‖e‖²`.
private noncomputable def cosSq (e w : E) : ℝ := inner ℝ e w ^ 2 / ‖w‖ ^ 2

omit [CompleteSpace E] in
private lemma cosSq_scale (e : E) (c : ℝ) (hc : 0 < c) (w : E) : cosSq e (c • w) = cosSq e w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  simp only [cosSq, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow]
  field_simp

private lemma cosSq_hasGradientAt (e : E) (w : E) (hw : w ≠ 0) :
    HasGradientAt (cosSq e) (gradient (cosSq e) w) w := by
  refine DifferentiableAt.hasGradientAt ?_
  have hn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  have h1 : DifferentiableAt ℝ (fun x : E => inner ℝ e x) w := (innerSL ℝ e).differentiableAt
  have h2 : DifferentiableAt ℝ (fun x : E => ‖x‖ ^ 2) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt.differentiableAt
  have h3 := (h1.fun_pow 2).mul (h2.fun_inv hn)
  unfold cosSq
  simp only [div_eq_mul_inv]
  exact h3

-- The gradient of this loss is orthogonal to `w` and scales as `c⁻¹`.
example (e w : E) (hw : w ≠ 0) (c : ℝ) (hc : 0 < c) :
    inner ℝ (gradient (cosSq e) w) w = 0 ∧
      gradient (cosSq e) (c • w) = c⁻¹ • gradient (cosSq e) w := by
  obtain ⟨h1, h2⟩ := scale_invariant_gradient (cosSq_scale e) (cosSq_hasGradientAt e) hw
  exact ⟨h1, h2 c hc⟩

-- Gradient descent on this loss with weight decay `lam` and step `η`.
private noncomputable def decayRun (e w₀ : E) (η lam : ℝ) : ℕ → E
  | 0 => w₀
  | t + 1 => (1 - η * lam) • decayRun e w₀ η lam t - η • gradient (cosSq e) (decayRun e w₀ η lam t)

-- Gradient descent on this loss with the steps `η t`.
private noncomputable def plainRun (e w₀ : E) (η : ℕ → ℝ) : ℕ → E
  | 0 => w₀
  | t + 1 => plainRun e w₀ η t - η t • gradient (cosSq e) (plainRun e w₀ η t)

-- Weight decay is the exponential schedule, for this loss.
example (e w₀ : E) (hw₀ : w₀ ≠ 0) (η lam : ℝ) (hηlam : η * lam < 1) (t : ℕ) :
    decayRun e w₀ η lam t =
      (1 - η * lam) ^ t • plainRun e w₀ (fun t => η / (1 - η * lam) ^ (2 * t + 1)) t :=
  weight_decay_is_exponential_schedule (cosSq_scale e) (cosSq_hasGradientAt e) hηlam
    (decayRun e w₀ η lam) (plainRun e w₀ (fun t => η / (1 - η * lam) ^ (2 * t + 1))) hw₀
    (fun _ => rfl) rfl (fun _ => rfl) t

-- The step is absorbed by the scale, for this loss.
example (e w₀ : E) (hw₀ : w₀ ≠ 0) (η c : ℝ) (hc : 0 < c) (t : ℕ) :
    plainRun e (c • w₀) (fun _ => c ^ 2 * η) t = c • plainRun e w₀ (fun _ => η) t :=
  step_absorbed_by_scale (cosSq_scale e) (cosSq_hasGradientAt e) hc (fun _ => η)
    (plainRun e w₀ (fun _ => η)) (plainRun e (c • w₀) (fun _ => c ^ 2 * η)) hw₀
    (fun _ => rfl) rfl (fun _ => rfl) t

-- The squared norm with weight decay follows its recursion, for this loss.
example (e w₀ : E) (hw₀ : w₀ ≠ 0) (η lam : ℝ) (hηlam : η * lam < 1) (t : ℕ) :
    ‖decayRun e w₀ η lam (t + 1)‖ ^ 2 = (1 - η * lam) ^ 2 * ‖decayRun e w₀ η lam t‖ ^ 2 +
      η ^ 2 * ‖gradient (cosSq e) (‖decayRun e w₀ η lam t‖⁻¹ • decayRun e w₀ η lam t)‖ ^ 2 /
        ‖decayRun e w₀ η lam t‖ ^ 2 :=
  (norm_recursion (cosSq_scale e) (cosSq_hasGradientAt e) (a := 1 - η * lam)
    (by linarith : (0 : ℝ) < 1 - η * lam).ne' (fun _ => η) (decayRun e w₀ η lam) hw₀
    (fun _ => rfl)).2.1 t

-- The scalar recursion with `b = 9/16` and `c = 1/4`.
private noncomputable def sqNorm : ℕ → ℝ
  | 0 => 1
  | t + 1 => 9 / 16 * sqNorm t + 1 / 4 / sqNorm t

-- From `r₀ = 1` the squared norm tends to `2/√7`, and the effective step `1/(2 r_t)` to `√7/4`.
example : Tendsto sqNorm atTop (𝓝 (2 / √7)) ∧
    Tendsto (fun t => 1 / 2 * (sqNorm t)⁻¹) atTop (𝓝 (√7 / 4)) := by
  obtain ⟨-, -, h3, h4⟩ := norm_equilibrium (b := 9 / 16) (c := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) sqNorm (by norm_num [sqNorm]) (fun _ => rfl)
  have e : √((1 / 4 : ℝ) / (1 - 9 / 16)) = 2 / √7 := by
    rw [show (1 / 4 : ℝ) / (1 - 9 / 16) = 4 / 7 by norm_num, Real.sqrt_div' _ (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e] at h3 h4
  refine ⟨h3, ?_⟩
  have h5 := h4.const_mul (1 / 2)
  convert h5 using 2
  have h7 : 0 < √(7 : ℝ) := by positivity
  field_simp
  norm_num

-- The fixed point of the squared norm, and the effective step there, in terms of `η`, `λ` and `G`.
example (η lam G : ℝ) (hη : 0 < η) (hG : 0 < G) (h0 : 0 < η * lam) (h2 : η * lam < 2) :
    √(η ^ 2 * G ^ 2 / (1 - (1 - η * lam) ^ 2)) = η * G / √(η * lam * (2 - η * lam)) ∧
      η / (η * G / √(η * lam * (2 - η * lam))) = √(η * lam * (2 - η * lam)) / G := by
  have hx : 0 < η * lam * (2 - η * lam) := by nlinarith
  constructor
  · rw [show 1 - (1 - η * lam) ^ 2 = η * lam * (2 - η * lam) by ring,
      Real.sqrt_div' _ hx.le, show η ^ 2 * G ^ 2 = (η * G) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  · have hs : 0 < √(η * lam * (2 - η * lam)) := Real.sqrt_pos.2 hx
    field_simp

end Cslib.MachineLearning.ScaleInvariantWeightDecay
