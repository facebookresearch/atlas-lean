/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Tactic

/-! # Meeting sorted half lists for subset sum -/

@[expose] public section
namespace SplitSubset

/-- **All subset sums of an indexed list, with multiplicities.**
For each entry keep both the omitted and included cases. Equal entries remain distinct
choices, and the empty list contributes the zero sum. Signed weights require no special case.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §14.2, Example 14.10, p. 259, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This represents the subsets in the real subset-sum example. -/
def sums {G : Type*} [AddMonoid G] : List G → List G
  | [] => [0]
  | x::xs => let l := sums xs; l ++ l.map (x+·)

/-- **Scan an ascending and a descending list for a prescribed pair sum.**
Return the verdict and the number of inspected head pairs. A sum below target discards the
ascending head; a sum above target discards the descending head. An empty side ends the
search. Each inspection uses at most two ordered comparisons.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §14.2, Example 14.10, p. 259, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This supplies a half-list search algorithm, not the decision tree upper bound stated
separately in the source. -/
def scan {G : Type*} [AddMonoid G] [LinearOrder G] (t : G) : List G → List G → Bool × Nat
  | [],_ | _,[] => (false,0)
  | a::as,b::bs =>
    if a+b=t then (true,1) else
    let z := if a+b<t then scan t as (b::bs) else scan t (a::as) bs
    (z.1,z.2+1)
termination_by l r => l.length+r.length

private theorem search {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (t : G) (l r : List G) (hl : l.Pairwise (· ≤ ·)) (hr : r.Pairwise (· ≥ ·)) :
    ((scan t l r).1 = true ↔ ∃ a ∈ l, ∃ b ∈ r, a+b=t) ∧ (scan t l r).2 ≤ l.length+r.length := by
  cases l with
  | nil => simp [scan]
  | cons a as =>
    cases r with
    | nil => simp [scan]
    | cons b bs =>
      by_cases hit : a+b=t
      · simp [scan,hit]; omega
      by_cases low : a+b<t
      · have q := search t as (b::bs) (List.pairwise_cons.mp hl).2 hr
        rw [scan,ite_eq_right hit,ite_eq_left low]
        refine ⟨q.1.trans ⟨fun ⟨x,hx,y,hy,e⟩ => ⟨x,.tail _ hx,y,hy,e⟩,?_⟩,?_⟩
        · rintro ⟨x,hx,y,hy,e⟩; rcases List.mem_cons.mp hx with rfl|h
          · have upper : y ≤ b := by
              rcases List.mem_cons.mp hy with rfl|h
              · rfl
              · exact (List.pairwise_cons.mp hr).1 y h
            have le : t ≤ x+b := e ▸ add_le_add_right upper x
            exact False.elim (low.not_ge le)
          · exact ⟨x,h,y,hy,e⟩
        · have z := q.2; simp only [List.length_cons] at z ⊢; omega
      · have q := search t (a::as) bs hl (List.pairwise_cons.mp hr).2
        rw [scan,ite_eq_right hit,ite_eq_right low]
        refine ⟨q.1.trans ⟨fun ⟨x,hx,y,hy,e⟩ => ⟨x,hx,y,.tail _ hy,e⟩,?_⟩,?_⟩
        · rintro ⟨x,hx,y,hy,e⟩; rcases List.mem_cons.mp hy with rfl|h
          · have lower : a ≤ x := by
              rcases List.mem_cons.mp hx with rfl|h
              · rfl
              · exact (List.pairwise_cons.mp hl).1 x h
            have le : a+y ≤ t := e ▸ add_le_add_left lower y
            exact False.elim (hit (le_antisymm le (le_of_not_gt low)))
          · exact ⟨x,hx,y,h,e⟩
        · have z := q.2; simp only [List.length_cons] at z ⊢; omega
termination_by l.length+r.length

private theorem appendMem {G : Type*} [AddCommMonoid G] (l r : List G) (t : G) :
    t ∈ sums (l++r) ↔ ∃ a ∈ sums l, ∃ b ∈ sums r, a+b=t := by
  induction l generalizing t with
  | nil => simp [sums]
  | cons x l ih =>
    simp only [List.cons_append,sums,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (⟨a,ha,b,hb,e⟩|⟨u,⟨a,ha,b,hb,rfl⟩,rfl⟩)
      · exact ⟨a,Or.inl ha,b,hb,e⟩
      · exact ⟨x+a,Or.inr ⟨a,ha,rfl⟩,b,hb,add_assoc ..⟩
    · rintro ⟨a,(ha|⟨u,hu,rfl⟩),b,hb,rfl⟩
      · exact Or.inl ⟨a,ha,b,hb,rfl⟩
      · exact Or.inr ⟨u+b,⟨u,hu,b,hb,rfl⟩,(add_assoc ..).symm⟩

/-- **After sorting, pair inspections are bounded by the sum of the two half-list sizes.**
For entries in a linearly ordered additive commutative group (such as $\mathbb R$) and blocks of
sizes $m$ and $n$, the scan accepts exactly the attainable subset sums of the concatenated input.
It inspects at most $2^m+2^n$ head pairs after generating and sorting the two lists. This bound
excludes preprocessing and counts head-pair inspections, each using at most two comparisons,
not bit operations on a real encoding. A target of one gives the source's decision question.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §14.2, Example 14.10, p. 259, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The example defines the input problem. This verified two-list algorithm and its explicit
pair-inspection bound are supplied here. -/
theorem halves {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (l r : List G) (t : G) :
    let x := (sums l).mergeSort; let y := (sums r).mergeSort (fun a b => decide (a ≥ b))
    ((scan t x y).1 = true ↔ t ∈ sums (l++r)) ∧ (scan t x y).2 ≤ 2^l.length+2^r.length := by
  have size (z : List G) : (sums z).length = 2^z.length := by
    induction z with | nil => rfl | cons x xs ih => simp [sums,ih,pow_succ]; omega
  have h := search t ((sums l).mergeSort) ((sums r).mergeSort (fun a b => decide (a ≥ b)))
    (List.pairwise_mergeSort' (· ≤ ·) _) (List.pairwise_mergeSort' (· ≥ ·) _)
  simpa [appendMem,size] using h

end SplitSubset
