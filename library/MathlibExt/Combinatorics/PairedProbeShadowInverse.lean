/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Two-slot membership from positive probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary addressing and collisions, pp. 66–67. Vadhan discusses dictionary lookups and
collisions. The joint-positive probe and complete identifiability criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PairedProbeShadowInverse
open Finset
variable {I : Type*} [DecidableEq I]

/-- **Joint-positive address probe.** A set of marked keys triggers the query when
it meets each of the two collision neighborhoods. Different marks may supply the two hits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary addressing and collisions, pp. 66–67. Vadhan describes hash address
collisions. This two-slot positive observation is defined here. -/
def fires (A B S : Finset I) := (∃ i∈S,i∈A) ∧ ∃ j∈S,j∈B

/-- **Single and paired marks classify all two-slot observations.** For finite
neighborhoods, singleton queries determine their intersection. Outside it, a pair succeeds
exactly when its members lie on opposite exclusive sides. If neither neighborhood contains
the other, these tests recover both neighborhoods up to exchange. With nested neighborhoods
only the intersection is determined, and any finite superset of it can be the other
neighborhood. This characterizes equality of readouts for arbitrary mark sets, even if empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary addressing and collisions, pp. 66–67. Vadhan studies dictionary lookup and
collisions. This reconstruction from single- and two-key probes and the nested exception are
proved here. -/
theorem classify (A B C D : Finset I) :
    let small := ∀ S : Finset I,S.card ≤ 2 → (fires A B S ↔ fires C D S)
    let nested := fun U V : Finset I ↦ U⊆V ∨ V⊆U
    (small ↔ ∀ S,fires A B S ↔ fires C D S) ∧
      (small ↔ (A=C ∧ B=D) ∨ (A=D ∧ B=C) ∨ (nested A B ∧ nested C D ∧ A∩B=C∩D)) := by
  classical
  intro small nested
  have all (h : small) S : fires A B S ↔ fires C D S := by
    have lift (U V X Y : Finset I) (h : ∀ Z : Finset I,Z.card ≤ 2 → fires U V Z → fires X Y Z)
        (yes : fires U V S) : fires X Y S := by
      obtain ⟨⟨i,hi,hit⟩,j,hj,jit⟩ := yes
      have pair : fires U V {i,j} := ⟨⟨i,by simp,hit⟩,j,by simp,jit⟩
      have size : ({i,j} : Finset I).card ≤ 2 := (card_insert_le ..).trans (by simp)
      obtain ⟨⟨a,ia,ax⟩,b,ib,byy⟩ := h _ size pair
      have sub : ({i,j} : Finset I)⊆S := insert_subset hi (singleton_subset_iff.mpr hj)
      exact ⟨⟨a,sub ia,ax⟩,b,sub ib,byy⟩
    exact ⟨lift _ _ _ _ (fun Z sz ↦ (h Z sz).mp),lift _ _ _ _ (fun Z sz ↦ (h Z sz).mpr)⟩
  have singles (h : small) (i : I) : (i∈A ∧ i∈B) ↔ i∈C ∧ i∈D := by simpa [fires] using all h {i}
  have pairs (h : small) (i j : I) : ((i∈A ∨ j∈A) ∧ (i∈B ∨ j∈B)) ↔ (i∈C ∨ j∈C) ∧ (i∈D ∨ j∈D) := by
    simpa [fires] using all h {i,j}
  have expand (U V : Finset I) (rel : nested U V) S : fires U V S ↔ ∃ i∈S,i∈U∩V := by
    constructor
    · rintro ⟨⟨i,hi,iu⟩,j,hj,jv⟩; rcases rel with sub|sub
      · exact ⟨i,hi,mem_inter.mpr ⟨iu,sub iu⟩⟩
      · exact ⟨j,hj,mem_inter.mpr ⟨sub jv,jv⟩⟩
    · rintro ⟨i,hi,uv⟩; exact ⟨⟨i,hi,(mem_inter.mp uv).1⟩,i,hi,(mem_inter.mp uv).2⟩
  have nonnest (U V X Y : Finset I) (eq : ∀ S,fires U V S ↔ fires X Y S) (u : nested U V) :
      nested X Y := by
    by_contra bad; change ¬(X⊆Y ∨ Y⊆X) at bad
    obtain ⟨i,ix,iy⟩ := Finset.not_subset.mp (fun h ↦ bad (Or.inl h))
    obtain ⟨j,jy,jx⟩ := Finset.not_subset.mp (fun h ↦ bad (Or.inr h))
    have pos : fires X Y {i,j} := ⟨⟨i,by simp,ix⟩,j,by simp,jy⟩
    obtain ⟨z,hz,hit⟩ := (expand _ _ u _).mp ((eq _).mpr pos)
    have single : fires X Y {z} := (eq _).mp (by simpa [fires] using mem_inter.mp hit)
    simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> simp_all [fires]
  refine ⟨⟨all,fun h S _ ↦ h S⟩,⟨?_,?_⟩⟩
  · intro h; by_cases nestedAB : nested A B
    · right; right; refine ⟨nestedAB,nonnest _ _ _ _ (all h) nestedAB,?_⟩
      ext i; simpa only [mem_inter] using singles h i
    · obtain ⟨i,ia,ib⟩ := Finset.not_subset.mp (fun s ↦ nestedAB (Or.inl s))
      obtain ⟨j,jb,ja⟩ := Finset.not_subset.mp (fun s ↦ nestedAB (Or.inr s))
      have pins := pairs h i j; have si := singles h i; have sj := singles h j
      have orient : (i∈C ∧ i∉D ∧ j∈D ∧ j∉C) ∨ (i∈D ∧ i∉C ∧ j∈C ∧ j∉D) := by
        simp only [ia,ib,ja,jb,true_or,or_true,and_true,and_false,true_iff,false_iff] at pins si sj
        clear * - pins si sj; tauto
      rcases orient with ⟨ic,id,jd,jc⟩|⟨id,ic,jc,jd⟩
      · left; constructor <;> ext z
        · simpa [ja,jb,jc,jd] using pairs h j z
        · simpa [ia,ib,ic,id] using pairs h i z
      · right; left; constructor <;> ext z
        · simpa [ja,jb,jc,jd] using pairs h j z
        · simpa [ia,ib,ic,id] using pairs h i z
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨a,b,eq⟩) S _
    · rfl
    · exact and_comm
    · rw [expand _ _ a,expand _ _ b,eq]

end MathlibExt.Combinatorics.PairedProbeShadowInverse
