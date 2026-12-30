/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.OptimalStopping.ProjectedValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for optimal stopping with a projected value function

* The bound on the projected fixed point is attained. On the cycle of four states visited in turn,
  with uniform weights, `γ = 2/3`, a stopping reward `-2` below every value, and the projection onto
  the multiples of `v = (2, 1, 0, 1)`, the reward `r = (-11/9, 2/3, 13/9, -4/9)` gives
  `Q* = (-1/3, 4/3, 1, -2/3)`, the projected fixed point `Q̂ = (-4/3, -2/3, 0, -2/3)` and
  `Π Q* = 0`; then `N (Q* - Q̂) = 6 = N (Q* - Π Q*) / (1 - γ ^ 2)`.
* The two theorems combine into `N (V* - V̂) ≤ N (Q* - Π Q*) / ((1 - γ) ^ 2 * (1 - γ ^ 2))` for the
  rule built from the projected fixed point.
-/

namespace MathlibExtTest.Probability.OptimalStopping.ProjectedValue

open ProbabilityTheory.ProjectedStopping

/-! ### The bound on the projected fixed point is attained -/

/-- The cycle: state `s` moves to `s + 1`. -/
def cyc : Fin 4 → Fin 4 → ℝ := fun s y => if y = s + 1 then 1 else 0

/-- The feature. -/
def v : Fin 4 → ℝ := ![2, 1, 0, 1]

/-- The projection onto the multiples of `v` for uniform weights. -/
noncomputable def projV (x : Fin 4 → ℝ) : Fin 4 → ℝ := fun s => (∑ t, x t * v t) / 6 * v s

/-- The reward of continuing. -/
noncomputable def rew : Fin 4 → ℝ := ![-11 / 9, 2 / 3, 13 / 9, -4 / 9]

/-- The value of continuing. -/
noncomputable def Qstar : Fin 4 → ℝ := ![-1 / 3, 4 / 3, 1, -2 / 3]

/-- The projected fixed point. -/
noncomputable def Qhat : Fin 4 → ℝ := ![-4 / 3, -2 / 3, 0, -2 / 3]

theorem projV_mem (x : Fin 4 → ℝ) : projV x ∈ Submodule.span ℝ {v} :=
  Submodule.mem_span_singleton.2 ⟨(∑ t, x t * v t) / 6, funext fun s => by simp [projV]⟩

theorem projV_orth (x : Fin 4 → ℝ) :
    ∀ φ ∈ Submodule.span ℝ {v}, ∑ s, (fun _ => (1 : ℝ)) s * (x s - projV x s) * φ s = 0 := by
  intro φ hφ
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hφ
  simp only [projV, v, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

/-- With uniform weights and the stopping reward `-2`, the projection is exact for the bound:
`Q*` is the fixed point, `Q̂` the projected fixed point, and both sides of the bound equal `6`. -/
example :
    (fun s => rew s + 2 / 3 * ∑ y, cyc s y * max (-2) (Qstar y)) = Qstar ∧
    projV (fun s => rew s + 2 / 3 * ∑ y, cyc s y * max (-2) (Qhat y)) = Qhat ∧
    ∑ s, (1 : ℝ) * (Qstar s - Qhat s) ^ 2 =
      (∑ s, (1 : ℝ) * (Qstar s - projV Qstar s) ^ 2) / (1 - (2 / 3) ^ 2) ∧
    ∑ s, (1 : ℝ) * (Qstar s - Qhat s) ^ 2 = 6 := by
  refine ⟨funext fun s => ?_, funext fun s => ?_, ?_, ?_⟩
  · fin_cases s <;> norm_num [cyc, rew, Qstar, Fin.sum_univ_four]
  · fin_cases s <;> norm_num [projV, cyc, rew, Qhat, v, Fin.sum_univ_four]
  · norm_num [projV, Qstar, Qhat, v, Fin.sum_univ_four]
  · norm_num [Qstar, Qhat, Fin.sum_univ_four]

/-- The hypotheses of the first theorem hold in this example, so its third item applies. -/
example :
    ∑ s, (1 : ℝ) * (Qstar s - Qhat s) ^ 2 ≤
      (∑ s, (1 : ℝ) * (Qstar s - projV Qstar s) ^ 2) / (1 - (2 / 3) ^ 2) := by
  have hcyc : ∀ y : Fin 4, ∑ s, cyc s y = 1 := fun y => by
    fin_cases y <;> simp [cyc] <;> decide
  have h := (projected_stopping_fixedPoint cyc (fun s y => by unfold cyc; split_ifs <;> norm_num)
    (fun s => by simp [cyc]) (fun _ => 1) (fun _ => zero_le_one) (fun y => by simp [hcyc])
    rew (fun _ => -2) (γ := 2 / 3) (by norm_num) (by norm_num) _ projV projV_mem
    projV_orth).2.2 Qstar Qhat (funext fun s => by
      fin_cases s <;> norm_num [cyc, rew, Qstar, Fin.sum_univ_four]) (funext fun s => by
      fin_cases s <;> norm_num [projV, cyc, rew, Qhat, v, Fin.sum_univ_four])
  simpa using h

/-! ### The two theorems combined -/

/-- For the rule that stops where `g ≥ Q̂`, with `Q̂` the projected fixed point,
`N (V* - V̂) ≤ N (Q* - Π Q*) / ((1 - γ) ^ 2 * (1 - γ ^ 2))`. -/
example {S : Type*} [Fintype S] (P : S → S → ℝ) (hP0 : ∀ s y, 0 ≤ P s y)
    (hP1 : ∀ s, ∑ y, P s y ≤ 1) (d : S → ℝ) (hd0 : ∀ s, 0 ≤ d s)
    (hdP : ∀ y, ∑ s, d s * P s y ≤ d y) (r g : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (Φ : Submodule ℝ (S → ℝ)) (proj : (S → ℝ) → S → ℝ) (hproj : ∀ x, proj x ∈ Φ)
    (horth : ∀ x, ∀ φ ∈ Φ, ∑ s, d s * (x s - proj x s) * φ s = 0) (Qs Qh Vh : S → ℝ)
    (hs : (fun s => r s + γ * ∑ y, P s y * max (g y) (Qs y)) = Qs)
    (hh : proj (fun s => r s + γ * ∑ y, P s y * max (g y) (Qh y)) = Qh)
    (hv : (fun s => if Qh s ≤ g s then g s else r s + γ * ∑ y, P s y * Vh y) = Vh) :
    ∑ s, d s * (max (g s) (Qs s) - Vh s) ^ 2 ≤
      (∑ s, d s * (Qs s - proj Qs s) ^ 2) / ((1 - γ) ^ 2 * (1 - γ ^ 2)) := by
  have h3 := (projected_stopping_fixedPoint P hP0 hP1 d hd0 hdP r g hγ0 hγ1 Φ proj hproj
    horth).2.2 Qs Qh hs hh
  have h4 := ((stopping_rule_value_le P hP0 hP1 r g hγ0 hγ1 Qh).2.2 Qs Vh hs hv).2 d hd0 hdP
  have h1γ : 0 < (1 - γ) ^ 2 := by nlinarith
  calc ∑ s, d s * (max (g s) (Qs s) - Vh s) ^ 2
      ≤ (∑ s, d s * (Qs s - Qh s) ^ 2) / (1 - γ) ^ 2 := h4
    _ ≤ ((∑ s, d s * (Qs s - proj Qs s) ^ 2) / (1 - γ ^ 2)) / (1 - γ) ^ 2 :=
        div_le_div_of_nonneg_right h3 h1γ.le
    _ = (∑ s, d s * (Qs s - proj Qs s) ^ 2) / ((1 - γ) ^ 2 * (1 - γ ^ 2)) := by
        rw [div_div, mul_comm]

end MathlibExtTest.Probability.OptimalStopping.ProjectedValue
