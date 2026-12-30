/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.GroupAction.Pointwise
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Finite permutation groups and stabilizers of subsets

We consider classes of finite groups closed under subgroups and surjective images.
For each member we ask for a finite permutation group in the class that maps onto
it even after restriction to the stabilizer of any one subset. We also formulate
two bounds on actions, one for primitive groups and one for classes of groups.
-/

@[expose] public section

namespace DistinguishingSet

open scoped Pointwise

/-- A class of finite groups closed under subgroups and surjective images in which
each member is the image of a finite permutation group in the class by a map
surjective on every setwise stabilizer. Only groups with carrier in `Type` occur. -/
structure HasWitnesses (C : (G : Type) → [Group G] → Prop) : Prop where
  /-- Every subgroup of a finite member belongs to the class. -/
  subgroup : ∀ {G : Type} [Group G] [Finite G], C G → ∀ H : Subgroup G, C H
  /-- Every finite group that is a surjective image of a finite member belongs to the class. -/
  image : ∀ {G F : Type} [Group G] [Group F] [Finite G] [Finite F],
    C G → ∀ π : G →* F, Function.Surjective π → C F
  /-- Each finite member admits a single surjection from a finite permutation group
  in the class whose restriction to every subset stabilizer is still surjective. -/
  witness : ∀ {F : Type} [Group F] [Finite F], C F →
    ∃ (Y : Type) (_ : Finite Y) (P : Subgroup (Equiv.Perm Y)), C P ∧
      ∃ π : P →* F, ∀ B : Set Y, ∀ t : F, ∃ g : P, g.val '' B = B ∧ π g = t

/-- There is a threshold at least six above which every finite primitive permutation
group of degree `n` contains the alternating group or has `n + 1` pairwise inequivalent
subsets with trivial setwise stabilizers. -/
def PrimitiveBound : Prop :=
  ∃ K : ℕ, 6 ≤ K ∧ ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (P : Subgroup (Equiv.Perm Y)),
    MulAction.IsPreprimitive P Y → K < Nat.card Y →
      alternatingGroup Y ≤ P ∨
        ∃ B : Fin (Nat.card Y + 1) → Set Y,
          ∀ i j (g : P), g.val '' B i = B j → i = j ∧ g = 1

/-- There is a uniform bound `D` such that for each finite permutation group in
the class, some subset has a setwise stabilizer whose orbits all have size at most `D`. -/
def HasSmallOrbits (C : (G : Type) → [Group G] → Prop) : Prop :=
  ∃ D : ℕ, ∀ (Y : Type) [Finite Y] (P : Subgroup (Equiv.Perm Y)), C P →
    ∃ B : Set Y, ∀ y : Y, Nat.card (MulAction.orbit (MulAction.stabilizer P B) y) ≤ D

end DistinguishingSet
