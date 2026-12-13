/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Prod
import Mathlib.Tactic

/-!
# Moving between coordinate sheets outside a deleted box
-/

public section
open Set Function
namespace Topology.RectangularDeletion

variable {ι : Type*} {X : ι → Type*} (C A : ∀ i, Set (X i))

lemma outside_iff {x : ∀ i, X i} : x ∉ univ.pi A ↔ ∃ i, x i ∉ A i := by
  simp only [mem_univ_pi, not_forall]

@[expose]
def active : Set ι := {i | (C i \ A i).Nonempty}

@[expose]
def shared (p q : ∀ i, X i) : Prop := ∃ i, p i = q i ∧ p i ∉ A i

/-- **Three coordinate-sheet moves suffice outside a rectangular deletion.**
Inside a product of sets, remove the tuples belonging to a specified set in every coordinate.
If two distinct factors each have a surviving value, any two surviving tuples can be joined by
at most three moves, each keeping one coordinate fixed at a value outside its deleted set.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.39, printed p. 111. -/
theorem three_moves (two : ∃ i ∈ active C A, ∃ j ∈ active C A, i ≠ j)
    {x y : ∀ i, X i} (hx : x ∈ univ.pi C \ univ.pi A) (hy : y ∈ univ.pi C \ univ.pi A) :
    ∃ p ∈ univ.pi C, ∃ q ∈ univ.pi C, shared A x p ∧ shared A p q ∧ shared A q y := by
  classical
  obtain ⟨i, hi⟩ := (outside_iff A).mp hx.2
  obtain ⟨j, hj⟩ := (outside_iff A).mp hy.2
  by_cases e : i = j
  · subst j
    obtain ⟨a, ha, b, hb, ne⟩ := two
    have other : ∃ k ≠ i, (C k \ A k).Nonempty := by
      by_cases h : a = i
      · exact ⟨b, h ▸ ne.symm, hb⟩
      · exact ⟨a, h, ha⟩
    obtain ⟨k, hki, v, hv, hvo⟩ := other
    refine ⟨update x k v, (update_mem_pi_iff_of_mem hx.1).mpr (fun _ => hv),
      update y k v, (update_mem_pi_iff_of_mem hy.1).mpr (fun _ => hv), ?_⟩
    exact ⟨⟨i, (update_of_ne hki.symm ..).symm, hi⟩,
      ⟨k, by simp, by simpa using hvo⟩, ⟨i, update_of_ne hki.symm .., by
        simpa only [update_of_ne hki.symm] using hj⟩⟩
  · refine ⟨update y i (x i), (update_mem_pi_iff_of_mem hy.1).mpr (hx.1 i), y, hy.1, ?_⟩
    exact ⟨⟨i, by simp, hi⟩, ⟨j, update_of_ne (Ne.symm e) .., by
      simpa only [update_of_ne (Ne.symm e)] using hj⟩, j, rfl, hj⟩

lemma one_factor (k : ι) [DecidableEq ι]
    (only : ∀ j, j ≠ k → C j ⊆ A j) :
    univ.pi C \ univ.pi A = univ.pi (update C k (C k \ A k)) := by
  ext x; constructor
  · rintro ⟨hc, ha⟩ i _; by_cases h : i = k
    · subst i; rw [update_self]; refine ⟨hc k trivial, fun h => ha ?_⟩
      intro j _; by_cases e : j = k
      · subst j; exact h
      · exact only j e (hc j trivial)
    · simpa [update_of_ne h] using hc i trivial
  · intro hx; have hk : x k ∈ C k \ A k := by simpa using hx k trivial
    refine ⟨fun i _ => ?_, fun h => hk.2 (h k trivial)⟩
    by_cases h : i = k
    · subst i; exact hk.1
    · simpa [update_of_ne h] using hx i trivial

end Topology.RectangularDeletion
