/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Packing certificates for shortest hereditary dictionary parses -/

@[expose] public section
namespace PhrasePack
open Finset

/-- **A parse lists the starts of consecutive permitted nonempty phrases up to a right boundary.**
The indexed predicate can be read on the underlying word's half-open factors.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies contiguous word factors. The segmentation convention is local. Defined here. -/
inductive Run (A : Nat → Nat → Prop) : Nat → Nat → List Nat → Prop
  | nil {i} : Run A i i []
  | cons {i j n w} : i<j → A i j → Run A j n w → Run A i n (i::w)

/-- **A packing tests the shortest interval spanning each pair of positions.**
The positions lie in $[i,n)$. For every two selected positions $x<y$, the phrase $[x,y+1)$
must be forbidden. For a dictionary closed under taking nonempty subintervals, this says
exactly that no permitted phrase covers two selected positions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed letters. The dual witness positions are local. Defined here. -/
def Pack (A : Nat → Nat → Prop) (i n : Nat) (S : Finset Nat) :=
  (∀ x ∈ S,i≤x ∧ x<n) ∧ ∀ x ∈ S,∀ y ∈ S,x<y → ¬A x (y+1)

/-- **Longest-prefix parsing produces both a shortest segmentation and a maximum packing.**
Assume all singletons are permitted and every nonempty subfactor of a permitted
phrase is permitted. At every remaining suffix greedily take its longest permitted
prefix. The starts of the resulting phrases form a packing of equal cardinality.
This proves the two optima coincide, including for the empty word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
word factors. The certificate and optimality theorem are local. Proved here. -/
theorem dual (A : Nat → Nat → Prop) (n : Nat) (base : ∀ i < n, A i (i + 1))
    (down : ∀ i j l r, A i j → i ≤ l → l < r → r ≤ j → A l r) :
    let greedy := fun i j => A i j ∧ ∀ k≤n,A i k → k≤j
    (∀ i w,Run A i n w → ∀ S,Pack A i n S → S.card≤w.length) ∧
      ∃ w,Run greedy 0 n w ∧ Run A 0 n w ∧ w.Nodup ∧ Pack A 0 n w.toFinset := by
  classical
  intro greedy
  have bound {i t w} (p : Run A i t w) (S) (ok : Pack A i t S) : S.card≤w.length := by
    induction p generalizing S with
    | nil =>
      have empty : S=∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro x m; have h := ok.1 x m; omega
      simp [empty]
    | @cons i j t w ij phrase rest ih =>
      let L := S.filter (· < j); let R := S.filter (j ≤ ·)
      have pack : Pack A j t R := ⟨fun x m => ⟨(mem_filter.mp m).2,(ok.1 x (mem_filter.mp m).1).2⟩,
        fun x xm y ym => ok.2 x (mem_filter.mp xm).1 y (mem_filter.mp ym).1⟩
      have small : L.card≤1 := by
        apply card_le_one.mpr; intro x xm y ym
        have ex u (um : u ∈ L) v (vm : v ∈ L) (lt : u<v) : False :=
          (ok.2 _ (mem_filter.mp um).1 _ (mem_filter.mp vm).1 lt)
            (down i j u (v+1) phrase (ok.1 _ (mem_filter.mp um).1).1
              (by omega) (mem_filter.mp vm).2)
        rcases lt_trichotomy x y with l|e|r; · exact (ex _ xm _ ym l).elim
        · exact e
        · exact (ex _ ym _ xm r).elim
      have cover : L ∪ R=S := by ext; simp [L,R]; grind
      have card := card_union_le L R; rw [cover] at card; have le := ih R pack; simp; omega
  have build (k i : Nat) (h : n-i=k) (fit : i≤n) :
      ∃ w,Run greedy i n w ∧ Run A i n w ∧ w.Nodup ∧ Pack A i n w.toFinset := by
    induction k using Nat.strong_induction_on generalizing i with
    | ind k ih =>
      by_cases e : i=n
      · subst i; exact ⟨[],.nil,.nil,by simp,by simp [Pack]⟩
      let T := (range (n+1)).filter (A i); have ne : T.Nonempty :=
        ⟨i+1,mem_filter.mpr ⟨mem_range.mpr (by omega),base i (by omega)⟩⟩
      let j := T.max' ne; have jm := mem_filter.mp (max'_mem T ne)
      have jn : j≤n := by have := mem_range.mp jm.1; omega
      have max' l (ln : l≤n) (a : A i l) : l≤j :=
        le_max' T l (mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩)
      have ij : i<j := max' (i+1) (by omega) (base i (by omega))
      obtain ⟨w,g,p,nd,range',sep⟩ := ih (n-j) (by omega) j rfl jn
      have low x (m : x ∈ w) := range' x (List.mem_toFinset.mpr m)
      refine ⟨i::w,.cons ij ⟨jm.2,max'⟩ g,.cons ij jm.2 p,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_⟩
      · intro m; have := low i m; omega
      · intro x m; simp only [List.mem_toFinset,List.mem_cons] at m; rcases m with rfl|m
        · omega
        · have := low x m; omega
      · intro x xm y ym lt; simp only [List.mem_toFinset,List.mem_cons] at xm ym
        rcases xm with rfl|xm <;> rcases ym with rfl|ym
        · omega
        · intro bad; have hy := low y ym; have := max' (y+1) (by omega) bad; omega
        · have := low x xm; omega
        · exact sep _ (List.mem_toFinset.mpr xm) _ (List.mem_toFinset.mpr ym) lt
  exact ⟨fun _ _ p _ s => bound p _ s,build _ 0 rfl (Nat.zero_le _)⟩

end PhrasePack
