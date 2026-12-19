/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.LatticeSubshift

namespace CSLibExtTest.LatticeSubshift

open SymbolicDynamics.Lattice

-- One marked site breaks every nonzero vector, but never the zero vector.
example : IsStronglyAperiodic (fun i : Site 2 => decide (i = 0)) := by
  intro p hp
  exact ⟨0, by simp [BrokenAt, hp]⟩

example (x : Config 2 Bool) (i : Site 2) : ¬ BrokenAt x 0 i := by simp [BrokenAt]

example : ¬ IsStronglyAperiodic (fun _ : Site 1 => true) := by
  rw [isStronglyAperiodic_iff]
  intro h
  exact h (fun _ => 1) (fun he => one_ne_zero (congrFun he 0)) rfl

-- A translated singleton constraint is enforced at every site, not only at its origin.
private def mark : Pattern 1 Bool := ⟨{0}, fun _ => true⟩

example : mark.Appears (fun i => decide (i = fun _ => -3)) := by
  refine ⟨fun _ => -3, fun j => ?_⟩
  have hj : j.val = 0 := Finset.mem_singleton.mp j.property
  simp [hj, mark]

example (x : Config 1 Bool) : x ∈ avoiding {mark} ↔ ∀ i, x i = false := by
  constructor
  · intro hx i
    by_contra! hn
    apply hx mark rfl i
    intro j
    have hj : j.val = 0 := Finset.mem_singleton.mp j.property
    simp [hj, mark, hn]
  · intro h p hp i hi
    rw [Set.mem_singleton_iff] at hp
    subst p
    simpa [h, mark] using hi ⟨0, by simp [mark]⟩

-- Even the empty pattern appears everywhere, on any configuration.
example (p : Pattern 2 Bool) (hp : p.domain = ∅) : avoiding {p} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  apply hx p rfl 0
  intro j
  have hj := j.property
  simp [hp] at hj

example : IsEffective (Set.univ : Set (Config 2 Bool)) := by
  apply IsSofic.isEffective
  apply IsSFT.isSofic
  exact ⟨∅, by ext; simp [avoiding]⟩

-- A non-injective projection forgetting the input letter yields a singleton shift.
example : IsEffective ({fun _ => false} : Set (Config 1 Bool)) := by
  apply IsSofic.isEffective
  refine ⟨Bool, inferInstance, Set.univ, fun _ => false, ⟨∅, ?_⟩, ?_⟩
  · ext; simp [avoiding]
  · ext x
    exact ⟨fun hx => ⟨fun _ => true, trivial, (Set.mem_singleton_iff.mp hx).symm⟩,
      fun ⟨_, _, hx⟩ => Set.mem_singleton_iff.mpr hx.symm⟩

example : IsEffective (∅ : Set (Config 1 Bool)) := by
  apply IsSofic.isEffective
  refine ⟨Empty, inferInstance, Set.univ, Empty.elim, ⟨∅, ?_⟩, ?_⟩
  · ext; simp [avoiding]
  · symm
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨y, _, _⟩
    exact (y 0).elim

end CSLibExtTest.LatticeSubshift
