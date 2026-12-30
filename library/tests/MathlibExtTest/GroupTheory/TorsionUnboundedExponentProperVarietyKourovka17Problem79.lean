/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TorsionUnboundedExponentProperVarietyKourovka17Problem79

open MathlibExt.GroupTheory.TorsionUnboundedExponentProperVarietyKourovka17Problem79Wanted

example : torsionUnboundedExponentProperVariety :=
  torsionUnboundedExponentProperVariety_holds

-- The group is infinite. Every proposed positive exponent fails on a finite-order element,
-- while one fixed word works for all evaluations.
example : ∃ (G : Type) (_ : Group G), Group.FG G ∧ Infinite G ∧
    (∀ d : ℕ, 0 < d → ∃ x : G, IsOfFinOrder x ∧ x ^ d ≠ 1) ∧
    ∃ w : FreeGroup ℕ, w ≠ 1 ∧ ∀ φ : FreeGroup ℕ →* G, φ w = 1 := by
  obtain ⟨G, inst, hfg, ht, he, hlaw⟩ := torsionUnboundedExponentProperVariety_holds
  refine ⟨G, inst, hfg, not_finite_iff_infinite.mp (fun _ => Monoid.exponent_ne_zero_of_finite he),
    ?_, hlaw⟩
  intro d hd
  obtain ⟨x, hx⟩ := Monoid.exponent_eq_zero_iff_forall.mp he d hd
  exact ⟨x, ht x, hx⟩
