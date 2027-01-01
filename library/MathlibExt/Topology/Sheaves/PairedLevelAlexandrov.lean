/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Sheaves.Alexandrov

/-!
# An Alexandrov space with two points at every level

Points of one level are incomparable, and every point of a lower
level precedes every point of a higher level. The topology is the
native upper-set topology. The principal opens at the two points of
each level are recorded.
-/

@[expose] public section

set_option autoImplicit false

open TopologicalSpace

namespace Topology

/-- A point is its natural height together with one of two branches. -/
structure PairedLevel where
  level : ℕ
  branch : Bool
  deriving DecidableEq

namespace PairedLevel

instance : PartialOrder PairedLevel where
  le x y := x = y ∨ x.level < y.level
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (Nat.lt_trans hxy hyz)
  le_antisymm x y hxy hyx := by
    rcases hxy with hxy | hxy
    · exact hxy
    · rcases hyx with hyx | hyx
      · exact hyx.symm
      · exact False.elim (Nat.lt_asymm hxy hyx)

instance : DecidableLE PairedLevel := fun x y =>
  inferInstanceAs (Decidable (x = y ∨ x.level < y.level))

/-- The main point of the given level. -/
def main (n : ℕ) : PairedLevel := ⟨n, false⟩

/-- The other point of the given level. -/
def other (n : ℕ) : PairedLevel := ⟨n, true⟩

/-- The order includes every strict increase in level. -/
theorem le_of_level_lt {x y : PairedLevel} (h : x.level < y.level) : x ≤ y := Or.inr h

/-- The native topological space associated to this actual partial order. -/
abbrev space : TopCat := TopCat.of (WithUpperSet PairedLevel)

/-- The principal open at the main point is an actual upper-set open. -/
def principalMain (n : ℕ) : Opens space :=
  Alexandrov.principalOpen (main n : WithUpperSet PairedLevel)

/-- The principal open at the other point is an actual upper-set open. -/
def principalOther (n : ℕ) : Opens space :=
  Alexandrov.principalOpen (other n : WithUpperSet PairedLevel)

end PairedLevel

end Topology
