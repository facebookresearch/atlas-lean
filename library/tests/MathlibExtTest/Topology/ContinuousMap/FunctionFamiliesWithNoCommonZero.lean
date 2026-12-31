/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.FunctionFamiliesWithNoCommonZero

/-!
# Tests for `MathlibExt.Topology.ContinuousMap.FunctionFamiliesWithNoCommonZero`

Concrete checks exercising `VanishesAtNoPoint` via its defining equivalence.
-/

namespace MathlibExtTest.Topology.ContinuousMap.FunctionFamiliesWithNoCommonZero

open WantedExt.Topology.FunctionFamiliesWithNoCommonZeroWanted

-- A two-function family on `Bool` vanishes at no point even though each member has a zero.
example :
    (VanishesAtNoPoint Bool).val
      {fun b => if b then (1 : ℂ) else 0, fun b => if b then 0 else (1 : ℂ)} := by
  rw [(VanishesAtNoPoint Bool).property]
  intro b
  cases b
  · exact ⟨fun b => if b then 0 else 1, Or.inr rfl, one_ne_zero⟩
  · exact ⟨fun b => if b then 1 else 0, Or.inl rfl, one_ne_zero⟩

-- The constant-one singleton vanishes at no point on any type.
example (X : Type*) : (VanishesAtNoPoint X).val {fun _ => (1 : ℂ)} := by
  rw [(VanishesAtNoPoint X).property]
  exact fun _ => ⟨fun _ => 1, rfl, one_ne_zero⟩

-- The empty family and the constant-zero singleton both fail on `Bool`.
example : ¬ (VanishesAtNoPoint Bool).val ∅ := by
  rw [(VanishesAtNoPoint Bool).property]
  intro h
  obtain ⟨_, hf, _⟩ := h true
  exact hf

example : ¬ (VanishesAtNoPoint Bool).val {fun _ => (0 : ℂ)} := by
  rw [(VanishesAtNoPoint Bool).property]
  intro h
  obtain ⟨f, hf, hne⟩ := h false
  rw [hf] at hne
  exact hne rfl

-- On an empty domain, even the empty family vanishes at no point.
example : (VanishesAtNoPoint Empty).val ∅ := by
  rw [(VanishesAtNoPoint Empty).property]
  exact fun x => Empty.elim x

end MathlibExtTest.Topology.ContinuousMap.FunctionFamiliesWithNoCommonZero
