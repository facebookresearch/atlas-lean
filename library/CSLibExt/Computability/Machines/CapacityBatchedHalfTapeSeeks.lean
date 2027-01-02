/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Capacity-bounded collection trips on a half-tape -/

@[expose] public section
namespace DepotSeek
open Finset

/-- **For positive capacity $k$, the ceiling counts batches needed to carry a given number
of requests.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
integer addresses. The batch count uses natural ceiling division. -/
abbrev loads (m k : Nat) := m ⌈/⌉ k

/-- **Farthest-first batches minimize the sum of trip radii on the half-tape.**
For positive capacity, number requests in nonincreasing address order. At each positive
threshold a trip
reaching that far collects at most the capacity many requests there. The single
assignment grouping consecutive ranks in blocks of the capacity meets the resulting
bounds at all thresholds. Twice the radius sum is the length of out-and-back trips.
Empty trips and coincident requested cells require no special convention.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
head movement. The capacity-constrained optimum is local. Proved here. -/
theorem minimum {n : Nat} (x : Fin n → Nat) (sorted : Antitone x) (k : Nat) (pk : 0 < k) :
    let H := univ.sup x
    let tail' := fun d => univ.filter (fun i => d<x i)
    let cost := fun (g : Fin n → Nat) => ∑ d ∈ range H,((tail' d).image g).card
    let legal := fun (g : Fin n → Nat) => ∀ j,(univ.filter (fun i => g i=j)).card ≤ k
    let batch := fun i : Fin n => i.val/k
    legal batch ∧ (∀ d,((tail' d).image batch).card=loads (tail' d).card k) ∧
      IsLeast {b | ∃ g,legal g ∧ cost g=b} (∑ d ∈ range H,loads (tail' d).card k) ∧
      ∀ g,cost g=∑ j ∈ univ.image g,(univ.filter (fun i => g i=j)).sup x := by
  classical
  intro H tail' cost legal batch
  have ceil m t : loads m k ≤ t ↔ m ≤ t*k := by
    rw [loads, Nat.ceilDiv_eq_add_pred_div, Nat.div_le_iff_le_mul pk]; omega
  have low (s : Finset (Fin n)) g (ok : legal g) : loads s.card k ≤ (s.image g).card := by
    apply (ceil ..).2
    calc s.card = ∑ j ∈ s.image g,(s.filter (fun i => g i=j)).card := by
           exact card_eq_sum_card_fiberwise (fun _ m => mem_image_of_mem _ m)
         _ ≤ ∑ _j ∈ s.image g,k := by
           apply sum_le_sum; intro j _
           exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (ok j)
         _ = _ := by simp
  have cap : legal batch := by
    intro j; let s := univ.filter (fun i : Fin n => batch i=j)
    change s.card ≤ k
    have h : s.card ≤ (range k).card := by
      apply card_le_card_of_injOn (fun i => i.val%k)
      · intro i _; exact mem_range.mpr (Nat.mod_lt _ pk)
      · intro i im a am e; apply Fin.ext
        have l := (mem_filter.mp im).2; have r := (mem_filter.mp am).2
        change i.val/k=j at l; change a.val/k=j at r
        change i.val%k=a.val%k at e
        have p := Nat.mod_add_div i.val k; have q := Nat.mod_add_div a.val k
        rw [e,l] at p; rw [r] at q; exact p.symm.trans q
    simpa using h
  have exact' d : ((tail' d).image batch).card=loads (tail' d).card k := by
    apply le_antisymm _ (low _ _ cap)
    suffices sub : (tail' d).image batch ⊆ range (loads (tail' d).card k) by
      simpa using card_le_card sub
    intro j jm; obtain ⟨i,mem,rfl⟩ := mem_image.mp jm; have m := (mem_filter.mp mem).2
    have idx : i.val < (tail' d).card := by
      have inc : Iic i ⊆ tail' d := fun l hl =>
        mem_filter.mpr ⟨mem_univ _,m.trans_le (sorted (mem_Iic.mp hl))⟩
      have o := card_le_card inc; rw [Fin.card_Iic] at o; omega
    apply mem_range.mpr; by_contra! bad
    have v := (ceil _ _).1 bad; have b := Nat.div_mul_le_self i.val k; dsimp [batch] at v; omega
  refine ⟨cap,exact',⟨⟨batch,cap,by simp only [cost,exact']⟩,?_⟩,?_⟩
  · rintro b ⟨g,ok,rfl⟩; exact sum_le_sum (fun d _ => low _ _ ok)
  · intro g; dsimp only [cost]
    have eq d : ((tail' d).image g).card=∑ j ∈ univ.image g,
        if d<(univ.filter (fun i => g i=j)).sup x then 1 else 0 := by
      rw [sum_boole]; congr 1; ext j; simp [tail',Finset.lt_sup_iff]; grind
    simp_rw [eq]; rw [sum_comm]; apply sum_congr rfl; intro j _; rw [sum_boole]
    let R := (univ.filter (fun i => g i=j)).sup x
    have le : R ≤ H := Finset.sup_le (fun i _ => le_sup (f:=x) (mem_univ i))
    have e : ((range H).filter (fun d => d<R))=range R := by ext; simp; omega
    rw [e,card_range]; rfl

end DepotSeek
