/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Residual
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Incremental gap charging

Inserting a fresh coordinate creates one new gap to each already placed point. Distances
from the left and the right are combined by multiset addition, not by union. This matters
when the new point is equidistant from two old ones.
-/

@[expose] public section
namespace Int.Turnpike
open Finset MetaMathlibExt.Complexity.NPComplete.PartialDigestSuperset

/-- **New gaps to a proposed coordinate.** One occurrence for every placed point
strictly to its left or right. On a fresh proposal there are exactly `S.card` occurrences.

Source: the one-point extension rule for turnpike reconstruction, proved below. -/
def incident (S : Finset ℤ) (x : ℤ) : Multiset ℕ :=
  (S.filter (· < x)).val.map (fun a => (x-a).toNat) +
    (S.filter (x < ·)).val.map (fun b => (b-x).toNat)

private def first (x : ℤ) : ℤ ↪ ℤ × ℤ := ⟨fun a => (a,x),fun _ _ h => congrArg Prod.fst h⟩
private def second (x : ℤ) : ℤ ↪ ℤ × ℤ := ⟨fun b => (x,b),fun _ _ h => congrArg Prod.snd h⟩

/-- **Insertion accounts for precisely the new incident gaps.** Old distances persist
with their multiplicities. The computational test can therefore charge just the incident
multiset rather than measuring the entire extended set again.

Source: ordered-pair count for one fresh coordinate, proved here. -/
theorem distances_insert {S : Finset ℤ} {x : ℤ} (fresh : x ∉ S) :
    distances (insert x S) = incident S x + distances S := by
  let L := (S.filter (· < x)).map (first x); let H := (S.filter (x < ·)).map (second x)
  have left {a b : ℤ} : (a,b) ∈ L ↔ a ∈ S ∧ a < x ∧ b=x := by
    simp only [L,mem_map,mem_filter]; change (∃ t, (t ∈ S ∧ t<x) ∧ (t,x)=(a,b)) ↔ _; grind
  have right {a b : ℤ} : (a,b) ∈ H ↔ b ∈ S ∧ x < b ∧ a=x := by
    simp only [H,mem_map,mem_filter]; change (∃ t, (t ∈ S ∧ x<t) ∧ (x,t)=(a,b)) ↔ _; grind
  have dis : Disjoint L H := by
    refine disjoint_left.mpr ?_; rintro ⟨a,b⟩ m h; obtain ⟨_,_,rfl⟩ := left.mp m
    obtain ⟨hx,_,_⟩ := right.mp h; contradiction
  have pair : pairs (insert x S) \ pairs S = L.disjUnion H dis := by
    ext ⟨a,b⟩; simp only [Finset.mem_sdiff,Finset.mem_disjUnion,left,right,pairs,mem_filter,
      mem_product,mem_insert]; grind
  have eq := pending_add (S := S) (P := insert x S) (subset_insert x S)
  rw [pending,pair] at eq; rw [← eq]; unfold incident
  simp only [Finset.disjUnion_val,Multiset.map_add,L,H,Finset.map_val,Multiset.map_map]; rfl

/-- **The number of occurrences charged by one valid proposal.** No gap is dropped
when several placed points yield the same numerical distance.

Source: cardinality consequence of the incident-gap rule proved here. -/
theorem card_incident {S : Finset ℤ} {x : ℤ} (fresh : x ∉ S) : (incident S x).card = S.card := by
  have dis : Disjoint (S.filter (· < x)) (S.filter (x < ·)) := by
    apply disjoint_left.mpr; intro z hz hm; exact (mem_filter.mp hz).2.asymm (mem_filter.mp hm).2
  have all : S.filter (· < x) ∪ S.filter (x < ·) = S := by
    ext a; simp only [mem_union,mem_filter]; have ne : a ∈ S → a ≠ x := fun m e => fresh (e ▸ m)
    constructor
    · rintro (h|h) <;> exact h.1
    · intro m; rcases lt_or_gt_of_ne (ne m) with l|r
      · exact .inl ⟨m,l⟩
      · exact .inr ⟨m,r⟩
  have h := congrArg Finset.card all; rw [card_union_of_disjoint dis] at h
  simpa only [incident,Multiset.card_add,Multiset.card_map,Finset.card_val] using h

/-- **Triangular input size is necessary.** A set with `k` distinct points has one
positive distance for every unordered pair, with the same total multiplicity even if
many distances have the same value.

Source: induction using the verified one-point update. -/
theorem card_distances (P : Finset ℤ) : (distances P).card = P.card.choose 2 := by
  induction P using Finset.induction_on with
  | empty => simp [distances_eq_map_pairs,pairs]
  | @insert x S fresh ih => rw [distances_insert fresh,Multiset.card_add,card_incident fresh,ih,
      card_insert_of_notMem fresh,Nat.choose_succ_succ,Nat.choose_one_right]

end Int.Turnpike
