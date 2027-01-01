/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.Renegotiation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases

/-!
# An option to choose the decision

Both the state and the decision lie in the unit interval. The first agent receives `xθ + 1`
and the other agent its negative. Choosing `1` is optimal even at the lower endpoint, where
all choices tie. The transfer changes the initial utilities, not the envelope integrand.
-/

namespace DomainsTest.Economics.MechanismDesign.Renegotiation

open Set Domains.Economics.MechanismDesign.Renegotiation

private abbrev D := Icc (0 : ℝ) 1

private def high : D := ⟨1, zero_le_one, le_rfl⟩

private noncomputable def slope (i : Fin 2) (x : D) : ℝ := if i = 0 then x.val else -x.val

private noncomputable def market : Environment D 0 1 where
  ordered := zero_le_one
  utility i x θ := slope i x * θ.val
  marginal i p := slope i p.1
  surplus _ := 0
  continuous_utility i θ := by
    by_cases h : i = 0 <;> simp [slope, h] <;> fun_prop
  hasDeriv i x θ := by
    refine (hasDerivAt_const_mul (x := θ.val) (slope i x)).hasDerivWithinAt.congr ?_ ?_
    · intro s hs
      rw [IccExtend_of_mem _ _ hs]
    · rw [IccExtend_of_mem _ _ θ.property]
  continuous_marginal i := by
    by_cases h : i = 0 <;> simp [slope, h] <;> fun_prop
  efficient x θ := by simp [slope]

example : market.SingleCrossing 0 := fun _ _ _ h => h

example : market.ConditionPM :=
  ⟨⟨0, le_rfl, zero_le_one⟩, high, fun x _ => x.property⟩

private noncomputable def menu : Mechanism.{0, 0} D where
  Message := Fin.cases (motive := fun _ : Fin 2 => Type) (↥D) fun _ => Unit
  decision m := m 0
  transfer _ i := slope i high
  balanced _ := by simp [slope]

example : menu.IsOptionFor 0 := by
  intro j hj
  fin_cases j
  · exact (hj rfl).elim
  · exact ⟨inferInstanceAs (Unique Unit)⟩

private noncomputable def utilities (θ : D) (i : Fin 2) : ℝ :=
  slope i high * θ.val + slope i high

example : Environment.Implementable.{0, 0} market utilities := by
  let m : ∀ i, menu.Message i := Fin.cases high fun _ => ()
  refine ⟨menu, fun θ => ⟨m, ?_, fun _ => rfl⟩⟩
  intro i y
  fin_cases i
  · change slope 0 (Function.update m 0 y 0) * θ.val + slope 0 high ≤
      slope 0 high * θ.val + slope 0 high
    rw [Function.update_self]
    have hy : slope 0 y ≤ slope 0 high := (show ↥D from y).property.2
    exact add_le_add (mul_le_mul_of_nonneg_right hy θ.property.1) le_rfl
  · change slope 1 (Function.update m 1 y 0) * θ.val + slope 1 high ≤
      slope 1 (m 0) * θ.val + slope 1 high
    rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]

example : market.GeneratedBy utilities (fun _ => high) := by
  refine ⟨measurable_const, fun i θ => ?_⟩
  change slope i high * θ.val + slope i high = slope i high * 0 + slope i high +
    ∫ _s in (0 : ℝ)..θ.val, slope i high
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_zero, zero_add, mul_comm,
    add_comm]

example (θ : D) (i : Fin 2) :
    IntervalIntegrable (market.marginalAlong id i) MeasureTheory.volume 0 θ :=
  market.intervalIntegrable_marginalAlong measurable_id i θ

-- Paying both agents one would exceed the zero surplus.
example : ¬ Environment.Implementable.{0, 0} market (fun _ _ => 1) := by
  intro h
  have he := h.sum_eq_surplus high
  simp [market] at he

end DomainsTest.Economics.MechanismDesign.Renegotiation
