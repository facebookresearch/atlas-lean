/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.ZFC.InaccessibleVonNeumann

/-! # Tests for replacement in the inaccessible cumulative hierarchy -/

namespace MathlibExtTest.SetTheory.ZFC

open ZFSet Cardinal

universe u

/-- Replacement collects the powersets of all the elements of a set into another set
in the hierarchy. This uses an indexed family rather than just a constant range. -/
example {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) {a : ZFSet.{u}}
    (ha : a ∈ vonNeumann κ.ord) :
    ∃ b ∈ vonNeumann κ.ord, ∀ y : ZFSet.{u}, y ∈ b ↔ ∃ x ∈ a, powerset x = y := by
  have hM := isSecondOrderZFCModel_vonNeumann_ord hκ
  let f : a → ZFSet.{u} := fun x => powerset x.val
  have hf (x : a) : f x ∈ vonNeumann κ.ord :=
    hM.power x.val (hM.transitive.mem_trans x.property ha)
  refine ⟨range f, hM.replacement a ha f hf, fun y => mem_range.trans ?_⟩
  exact ⟨fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩

end MathlibExtTest.SetTheory.ZFC
