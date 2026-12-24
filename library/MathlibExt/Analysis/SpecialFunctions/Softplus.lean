/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import MathlibExt.Analysis.SpecialFunctions.SigmoidLogOdds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The softplus function

`Real.softplus x = log (1 + exp x)`. Its derivative is the logistic function `Real.sigmoid`
(`Real.hasDerivAt_softplus`), and since `Real.sigmoid` is monotone, softplus is convex on `ℝ`
(`Real.convexOn_softplus`). For `a, b > 0`, the weighted logistic loss
`u ↦ a * softplus (-u) + b * softplus u` has its unique minimum at the log odds `log (a / b)`
(`Real.mul_softplus_neg_add_mul_softplus_lt_of_ne_log_div`).
-/

@[expose] public section

open Set

namespace Real

/-- The softplus function `x ↦ log (1 + exp x)`. -/
noncomputable def softplus (x : ℝ) : ℝ := log (1 + exp x)

/-- The derivative of softplus is the logistic function `sigmoid`. -/
theorem hasDerivAt_softplus (x : ℝ) : HasDerivAt softplus (sigmoid x) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + exp t) (exp x) x := (hasDerivAt_exp x).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => log (1 + exp t)) (exp x / (1 + exp x)) x :=
    h1.log (by positivity)
  have h3 : exp x / (1 + exp x) = sigmoid x := by
    rw [sigmoid_def, exp_neg]
    have hexp : exp x ≠ 0 := exp_ne_zero x
    have hne : (1 : ℝ) + (exp x)⁻¹ ≠ 0 := by positivity
    field_simp
    ring
  rw [h3] at h2
  exact h2

/-- Softplus is convex on `ℝ`: its derivative `sigmoid` is monotone. -/
theorem convexOn_softplus : ConvexOn ℝ univ softplus := by
  have hderiv : deriv softplus = sigmoid := funext fun x => (hasDerivAt_softplus x).deriv
  refine MonotoneOn.convexOn_of_deriv convex_univ ?_ ?_ ?_
  · exact fun x _ => (hasDerivAt_softplus x).continuousAt.continuousWithinAt
  · rw [interior_univ]
    exact fun x _ => (hasDerivAt_softplus x).differentiableAt.differentiableWithinAt
  · rw [interior_univ, hderiv]
    exact sigmoid_monotone.monotoneOn _

/-- **The log odds minimize a weighted logistic loss.** For real numbers $a > 0$ and $b > 0$, the
function $f(u) = a \log(1 + e^{-u}) + b \log(1 + e^{u})$ satisfies $f(\log(a/b)) < f(u)$ for every
real $u \ne \log(a/b)$: its minimum over $\mathbb R$ is attained at $u = \log(a/b)$ and nowhere
else.

Source: derived here. -/
theorem mul_softplus_neg_add_mul_softplus_lt_of_ne_log_div {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ≠ log (a / b)) :
    a * softplus (-log (a / b)) + b * softplus (log (a / b)) <
      a * softplus (-u) + b * softplus u := by
  have hab : 0 < a + b := add_pos ha hb
  have hneg (z : ℝ) : softplus (-z) = -log (sigmoid z) := by
    rw [sigmoid_def, log_inv, neg_neg, softplus]
  have hpos (z : ℝ) : softplus z = -log (1 - sigmoid z) := by
    rw [← sigmoid_neg, ← hneg, neg_neg]
  set p := a / (a + b) with hp
  have hstar : sigmoid (log (a / b)) = p := by
    rw [log_div ha.ne' hb.ne', sigmoid_log_sub_log ha hb]
  rw [hneg, hpos, hneg u, hpos u, hstar]
  set s := sigmoid u with hs
  have hs0 : 0 < s := sigmoid_pos u
  have hs1 : 0 < 1 - s := sub_pos.2 (sigmoid_lt_one u)
  have hp0 : 0 < p := div_pos ha hab
  have hq : 1 - p = b / (a + b) := by
    rw [hp]
    field_simp
    ring
  have hq0 : 0 < 1 - p := by
    rw [hq]
    exact div_pos hb hab
  have hsp : s ≠ p := fun h => hu (sigmoid_injective (by rw [← hs, h, hstar]))
  have hxy : s / p ≠ (1 - s) / (1 - p) := by
    intro h
    rw [div_eq_div_iff hp0.ne' hq0.ne'] at h
    exact hsp (by linarith)
  -- Strict concavity of `log` at the points `s / p` and `(1 - s) / (1 - p)`, weights `p, 1 - p`.
  have key : p * log (s / p) + (1 - p) * log ((1 - s) / (1 - p)) <
      log (p * (s / p) + (1 - p) * ((1 - s) / (1 - p))) :=
    strictConcaveOn_log_Ioi.2 (div_pos hs0 hp0) (div_pos hs1 hq0) hxy hp0 hq0 (by ring)
  have hsum : p * (s / p) + (1 - p) * ((1 - s) / (1 - p)) = 1 := by
    field_simp
    ring
  rw [hsum, log_one, log_div hs0.ne' hp0.ne', log_div hs1.ne' hq0.ne'] at key
  have h1 : (a + b) * p = a := by
    rw [hp]
    field_simp
  have h2 : (a + b) * (1 - p) = b := by
    rw [hq]
    field_simp
  have e : a * (log s - log p) + b * (log (1 - s) - log (1 - p)) =
      (a + b) * (p * (log s - log p) + (1 - p) * (log (1 - s) - log (1 - p))) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, h1, h2]
  have hlt : a * (log s - log p) + b * (log (1 - s) - log (1 - p)) < 0 := by
    rw [e]
    exact mul_neg_of_pos_of_neg hab key
  linarith

end Real
