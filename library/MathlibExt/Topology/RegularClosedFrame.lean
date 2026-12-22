/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Closure

/-!
# Regular closed sets and frames

A subset `X` of a topological space `T` is regular closed when it is the closure of its interior.
The regular closed sets form a Boolean algebra `RC(T)` under inclusion, with `X + Y = X ∪ Y`,
`X · Y = closure (interior (X ∩ Y))`, `-X = closure Xᶜ`, `0 = ∅` and `1 = T`. A frame is a
topological space together with a Boolean subalgebra of `RC(T)`.

This file defines regular closed sets, the three Boolean operations on them, and frames as
families of regular closed sets containing `∅` and `T` and closed under the three operations,
which is what a Boolean subalgebra of `RC(T)` with these operations amounts to. It proves that
the operations preserve regular closedness, so that all regular closed sets form a frame. That
`RC(T)` is a Boolean algebra with exactly these operations is the separate wanted statement
`Topology.RegularClosedWanted.exists_booleanAlgebra_regularClosed`.
-/

@[expose] public section

namespace Topology.RegularClosed

variable {T : Type*} [TopologicalSpace T]

/-- A set is **regular closed** if it is the closure of its interior. -/
def IsRegularClosed (X : Set T) : Prop :=
  closure (interior X) = X

/-- The Boolean meet of regular closed sets: the closure of the interior of the intersection. -/
def rcInf (X Y : Set T) : Set T :=
  closure (interior (X ∩ Y))

/-- The Boolean complement of a regular closed set: the closure of the set-theoretic complement. -/
def rcCompl (X : Set T) : Set T :=
  closure Xᶜ

theorem IsRegularClosed.isClosed {X : Set T} (h : IsRegularClosed X) : IsClosed X := by
  rw [← h]
  exact isClosed_closure

theorem isRegularClosed_empty : IsRegularClosed (∅ : Set T) := by
  simp [IsRegularClosed]

theorem isRegularClosed_univ : IsRegularClosed (Set.univ : Set T) := by
  simp [IsRegularClosed]

/-- The closure of any open set is regular closed. -/
theorem isRegularClosed_closure_of_isOpen {U : Set T} (hU : IsOpen U) :
    IsRegularClosed (closure U) := by
  refine subset_antisymm ?_ ?_
  · exact closure_minimal interior_subset isClosed_closure |>.trans_eq' rfl
  · exact closure_mono (interior_maximal subset_closure hU)

/-- The closure of the interior of any set is regular closed. -/
theorem isRegularClosed_closure_interior (A : Set T) : IsRegularClosed (closure (interior A)) :=
  isRegularClosed_closure_of_isOpen isOpen_interior

theorem IsRegularClosed.union {X Y : Set T} (hX : IsRegularClosed X) (hY : IsRegularClosed Y) :
    IsRegularClosed (X ∪ Y) := by
  refine subset_antisymm ?_ ?_
  · exact closure_minimal interior_subset (hX.isClosed.union hY.isClosed)
  · rw [Set.union_subset_iff]
    constructor
    · conv_lhs => rw [← hX]
      exact closure_mono (interior_mono Set.subset_union_left)
    · conv_lhs => rw [← hY]
      exact closure_mono (interior_mono Set.subset_union_right)

theorem isRegularClosed_rcInf (X Y : Set T) : IsRegularClosed (rcInf X Y) :=
  isRegularClosed_closure_interior _

theorem IsRegularClosed.rcCompl {X : Set T} (h : IsRegularClosed X) :
    IsRegularClosed (rcCompl X) :=
  isRegularClosed_closure_of_isOpen h.isClosed.isOpen_compl

/-- **Frame.** A frame on a topological space `T` is a family `S` of regular closed subsets of
`T` that contains `∅` and `T` and is closed under the Boolean operations of `RC(T)`: union,
`X · Y = closure (interior (X ∩ Y))` and `-X = closure Xᶜ`. These are exactly the Boolean
subalgebras of `RC(T)` for those operations; a frame `(T, S)` is the pair of the ambient space
(here the type `T` with its topology) and `S`.

Source: [R. Kontchakov, Y. Nenov, I. Pratt-Hartmann and M. Zakharyaschev, *Topological logics
with connectedness over Euclidean spaces* (Sections 2.1–2.2, pp. A:7–A:8, and Section 2.3,
p. A:8)][kontchakov2013topological]. -/
structure Frame (T : Type*) [TopologicalSpace T] where
  /-- The regions of the frame. -/
  carrier : Set (Set T)
  isRegularClosed_of_mem : ∀ X ∈ carrier, IsRegularClosed X
  empty_mem : ∅ ∈ carrier
  univ_mem : Set.univ ∈ carrier
  union_mem : ∀ X ∈ carrier, ∀ Y ∈ carrier, X ∪ Y ∈ carrier
  rcInf_mem : ∀ X ∈ carrier, ∀ Y ∈ carrier, rcInf X Y ∈ carrier
  rcCompl_mem : ∀ X ∈ carrier, rcCompl X ∈ carrier

/-- The frame `(T, RC(T))` of all regular closed sets. -/
def Frame.full (T : Type*) [TopologicalSpace T] : Frame T where
  carrier := {X | IsRegularClosed X}
  isRegularClosed_of_mem _ h := h
  empty_mem := isRegularClosed_empty
  univ_mem := isRegularClosed_univ
  union_mem _ hX _ hY := hX.union hY
  rcInf_mem X _ Y _ := isRegularClosed_rcInf X Y
  rcCompl_mem _ hX := hX.rcCompl

end Topology.RegularClosed
