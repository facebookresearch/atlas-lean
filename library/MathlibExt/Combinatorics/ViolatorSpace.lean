/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset

/-! # Finite violator spaces -/

@[expose] public section

/-- A **violator space** on a finite type of constraints `α` assigns to each subset `X`
the subset of constraints that violate it. No element of `X` violates `X` (consistency),
and enlarging `X` by constraints that do not violate it preserves the set of violators
(locality). A finite ground set can be represented by the subtype of its elements.

Source: S. Har-Peled, *Geometric Approximation Algorithms*,
[Chapter 22, Definition 22.6.2](https://sarielhp.org/book/chapters/lp.pdf). -/
structure ViolatorSpace (α : Type*) [DecidableEq α] [Fintype α] where
  /-- The constraints that violate the given subset. -/
  violators : Finset α → Finset α
  /-- No constraint of a set violates that set. -/
  consistency (X : Finset α) : Disjoint (violators X) X
  /-- Adding only nonviolating constraints leaves the violator set unchanged. -/
  locality {X Y : Finset α} : X ⊆ Y → Disjoint (violators X) Y → violators X = violators Y

namespace ViolatorSpace

variable {α : Type*} [DecidableEq α] [Fintype α] (V : ViolatorSpace α)

/-- Between nested subsets with the same violators, the set of violators is constant. -/
theorem monotonicity {X Y Z : Finset α} (hXY : X ⊆ Y) (hYZ : Y ⊆ Z)
    (hXZ : V.violators X = V.violators Z) :
    V.violators X = V.violators Y ∧ V.violators Y = V.violators Z := by
  have h : Disjoint (V.violators X) Y := by
    rw [hXZ]
    exact (V.consistency Z).mono_right hYZ
  exact ⟨V.locality hXY h, (V.locality hXY h).symm.trans hXZ⟩

/-- A **basis** of `X` is an inclusion-minimal subset of `X` with the same violators. -/
def IsBasis (B X : Finset α) : Prop :=
  B ⊆ X ∧ V.violators B = V.violators X ∧
    ∀ ⦃B' : Finset α⦄, B' ⊂ B → V.violators B' ≠ V.violators B

/-- The **combinatorial dimension** is the largest size of a basis of any subset of the ground.
The family includes the empty basis of the empty subset, also when the ground is empty. -/
noncomputable def dimension : ℕ := by
  classical
  exact (Finset.univ.filter fun B : Finset α ↦ ∃ X, V.IsBasis B X).sup Finset.card

end ViolatorSpace
