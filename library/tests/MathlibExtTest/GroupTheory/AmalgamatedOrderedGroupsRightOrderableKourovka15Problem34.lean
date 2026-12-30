/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Group.Basic
import MathlibExt.GroupTheory.AmalgamatedOrderedGroupsRightOrderableKourovka15Problem34

/-!
# Tests for right orders on amalgamated free products

The group `ℤˣ` of order two is not right-orderable, while the theorems apply to the trefoil knot
group, to free products and to the empty family.
-/

namespace AmalgamatedOrderedGroupsTest

open MathlibExt.GroupTheory
open MathlibExt.GroupTheory.AmalgamatedOrderedGroupsRightOrderableKourovka15Problem34Wanted
open Monoid

-- An element of order two excludes a right-invariant linear order.
example : ¬ IsRightOrderable ℤˣ := by
  rintro ⟨o, h⟩
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rcases o.le_total 1 (-1) with h' | h'
  · exact hne (o.le_antisymm _ _ (by simpa using h 1 (-1) (-1) h') h')
  · exact hne (o.le_antisymm _ _ h' (by simpa using h (-1) 1 (-1) h'))

/-- The maps `n ↦ 2n` and `n ↦ 3n` from `ℤ` to `ℤ`, whose amalgam is `⟨x, y | x² = y³⟩`. -/
def trefoil (i : Bool) : Multiplicative ℤ →* Multiplicative ℤ :=
  zpowGroupHom (if i then 2 else 3)

theorem trefoil_strictMono (i : Bool) : StrictMono (trefoil i) :=
  zpow_left_strictMono _ (by cases i <;> decide)

example : IsRightOrderable (PushoutI trefoil) :=
  amalgamOfOrderedGroupsRightOrderable_holds Bool (fun _ => Multiplicative ℤ) (Multiplicative ℤ)
    trefoil trefoil_strictMono

-- The order extends the orders of the factors, so both generators can be made positive.
example : ∃ _ : LinearOrder (PushoutI trefoil), MulRightMono (PushoutI trefoil) ∧
    ∀ i, 1 < PushoutI.of (φ := trefoil) i (.ofAdd 1) := by
  obtain ⟨o, ho, hi⟩ := exists_linearOrder_pushoutI trefoil trefoil_strictMono
  refine ⟨o, ho, fun i => ?_⟩
  simpa using hi i (show (1 : Multiplicative ℤ) < .ofAdd 1 by decide)

-- With a trivial amalgamated subgroup: free products of any family of ordered groups.
example {ι : Type} (G : ι → Type) [∀ i, Group (G i)] [∀ i, LinearOrder (G i)]
    [∀ i, MulLeftMono (G i)] [∀ i, MulRightMono (G i)] :
    IsRightOrderable (PushoutI fun i => (1 : Unit →* G i)) := by
  have : MulLeftMono Unit := ⟨fun _ _ _ _ => le_rfl⟩
  have : MulRightMono Unit := ⟨fun _ _ _ _ => le_rfl⟩
  exact amalgamOfOrderedGroupsRightOrderable_holds ι G Unit _ fun _ _ _ h => absurd h (lt_irrefl _)

-- With no factors: the amalgam is the ordered group `H` itself.
example (H : Type) [Group H] [LinearOrder H] [MulLeftMono H] [MulRightMono H] :
    IsRightOrderable (PushoutI (G := fun _ : Empty => H) fun _ => MonoidHom.id H) :=
  amalgamOfOrderedGroupsRightOrderable_holds Empty (fun _ => H) H _ fun i => i.elim

end AmalgamatedOrderedGroupsTest
