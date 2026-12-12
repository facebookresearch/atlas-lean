/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic

/-! # The width of an order-preserving stream dispatch -/

@[expose] public section
namespace LaneWidth
open Finset

/-- **A decreasing selection lists arrival indices whose departure ranks run backward.**
A finite set denotes its indices in increasing arrival order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
an order-preserving subsequence. Defined here. -/
abbrev Desc {n : Nat} (rank : Fin n → Nat) (S : Finset (Fin n)) :=
  StrictAntiOn rank (S : Set (Fin n))

/-- **A dispatch assigns records to lanes that cannot overtake within one lane.**
The argument $i$ is arrival order; its rank is its requested place in the output order.
A lane is allowed to be empty, and no bound on storage or timing is imposed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered subsequences. Defined here. -/
def Dispatch {n : Nat} (rank : Fin n → Nat) (k : Nat) :=
  ∃ lane : Fin n → Fin k,∀ i j,i<j → lane i=lane j → rank i<rank j

/-- **The least number of forward-only lanes is the longest decreasing subsequence length.**
The supplied departure ranks of the finite stream are distinct. The bound is necessary
for every dispatch and attained by one assignment. Some decreasing selection witnesses
the full width; an empty stream has width zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered subsequences. Proved here. -/
theorem minimum {n : Nat} (r : Fin n → Nat) (unique : Function.Injective r) :
    let D := (univ : Finset (Fin n)).powerset.filter (Desc r)
    let w := D.sup Finset.card
    (∃ S ∈ D,S.card=w) ∧ IsLeast {k | Dispatch r k} w ∧ ∀ k,Dispatch r k ↔ w≤k := by
  classical
  intro D w
  have eligible (s) : s ∈ D ↔ Desc r s := by simp [D]
  have empty : ∅ ∈ D := (eligible _).2 (by simp [Desc,StrictAntiOn])
  have attain (F : Finset (Finset (Fin n))) (e : F.Nonempty) :
      ∃ S ∈ F,S.card=F.sup Finset.card := by
    obtain ⟨S,m,h⟩ := exists_max_image F Finset.card e
    exact ⟨S,m,le_antisymm (le_sup (f:=Finset.card) m) (Finset.sup_le fun z zm => h z zm)⟩
  obtain ⟨S,sm,sw⟩ := attain D ⟨_,empty⟩
  let level (i : Fin n) := (D.filter (fun s => i ∈ s ∧ ∀ j ∈ s,j ≤ i)).sup Finset.card
  have witness (i : Fin n) : ∃ s ∈ D,i ∈ s ∧ (∀ j ∈ s,j ≤ i) ∧ s.card=level i := by
    let F := D.filter (fun s => i ∈ s ∧ ∀ j ∈ s,j ≤ i)
    have one : {i} ∈ F := by simp [F,eligible,Desc]
    obtain ⟨s,m,c⟩ := attain F ⟨_,one⟩; obtain ⟨sd,im,top⟩ := mem_filter.mp m
    exact ⟨s,sd,im,top,c⟩
  have bounds (i) : 0<level i ∧ level i≤w := by
    obtain ⟨s,sd,im,_,c⟩ := witness i; rw [←c]; exact ⟨card_pos.mpr ⟨i,im⟩,le_sup sd⟩
  have grow (i j) (ij : i<j) (fall : r j<r i) : level i<level j := by
    obtain ⟨s,sd,im,top,c⟩ := witness i; have dec := (eligible _).1 sd
    have missing : j ∉ s := fun h => (not_le.mpr ij) (top _ h)
    have next : Desc r (insert j s) := by
      intro a am b bm ab
      rcases mem_insert.mp (mem_coe.mp am) with rfl|aa <;>
        rcases mem_insert.mp (mem_coe.mp bm) with rfl|bb
      · omega
      · have := top _ bb; omega
      · by_cases e : a=i; · simpa [e] using fall
        have := dec (mem_coe.mpr aa) (mem_coe.mpr im) (lt_of_le_of_ne (top _ aa) e); omega
      · exact dec (mem_coe.mpr aa) (mem_coe.mpr bb) ab
    have good : insert j s ∈ D.filter (fun s => j ∈ s ∧ ∀ a ∈ s,a≤j) := by
      exact mem_filter.mpr ⟨(eligible _).2 next,mem_insert_self ..,fun a am =>
        (mem_insert.mp am).elim (fun e => e.le) (fun h => (top a h).trans ij.le)⟩
    have lo : (insert j s).card≤level j := le_sup good
    rw [card_insert_of_notMem missing,c] at lo; omega
  have lower (k) (h : Dispatch r k) : w≤k := by
    obtain ⟨lane,ok⟩ := h; have dec := (eligible _).1 sm
    have inj : Function.Injective (fun i : S => lane i.val) := by
      intro i j e; apply Subtype.ext; rcases lt_trichotomy i.val j.val with lt|eq|gt
      · have := ok _ _ lt e; have := dec (mem_coe.mpr i.property) (mem_coe.mpr j.property) lt; omega
      · exact eq
      · have := ok _ _ gt e.symm
        have := dec (mem_coe.mpr j.property) (mem_coe.mpr i.property) gt; omega
    simpa only [Fintype.card_coe,Fintype.card_fin,sw] using Fintype.card_le_of_injective _ inj
  have upper (k) (wk : w≤k) : Dispatch r k := by
    refine ⟨fun i => ⟨level i-1,by have := bounds i; omega⟩,?_⟩
    intro i j ij same; have eq := congrArg Fin.val same
    change level i-1=level j-1 at eq
    by_contra! no; have ne : r i≠r j := fun e => ij.ne (unique e)
    have := grow _ _ ij (by omega); have := bounds i; have := bounds j; omega
  exact ⟨⟨S,sm,sw⟩,⟨upper _ le_rfl,fun _ h => lower _ h⟩,fun k => ⟨lower k,upper k⟩⟩

end LaneWidth
