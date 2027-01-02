/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TaggedSizes
import Mathlib.Data.Set.Finite.Basic

/-! # Tests for the disjoint sum construction -/

open MetaMathlibExt Set

namespace TaggedSizes

universe u

private def atom (k : ℕ) : CombinatorialClass.{u} where
  Obj := PUnit.{u + 1}
  countable_obj := inferInstance
  size _ := k
  finite_layer _ := inferInstance

-- Even a single size-zero object gives two different tagged objects in a self-sum.
example :
    let X := atom.{0} 0
    ∃ a b : (tagged X X).Obj, a ≠ b ∧ (tagged X X).size a = 0 ∧ (tagged X X).size b = 0 := by
  intro X
  obtain ⟨left, right, ne, _⟩ := rules X X
  exact ⟨Sum.inl PUnit.unit, Sum.inr PUnit.unit, ne _ _, left _, right _⟩

-- Different universes and different sizes: only the right tag contributes to layer two.
example :
    let X := atom.{0} 1
    let Y := atom.{1} 2
    {z : X.Obj ⊕ Y.Obj | (tagged X Y).size z = 2} = Sum.inr '' (univ : Set Y.Obj) := by
  intro X Y
  rw [(rules X Y).2.2.2 2]
  simp [X, Y, atom]
  exact Set.empty_union _

end TaggedSizes
