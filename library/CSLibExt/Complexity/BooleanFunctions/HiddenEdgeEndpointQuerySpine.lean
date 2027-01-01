/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # Endpoint queries for one hidden edge -/

@[expose] public section
namespace EdgeSpine
open Finset

/-- **A named endpoint query splits the current candidate edges according to incidence.**
The hidden edge is an unordered two-element set. An already determined or empty
candidate family requires no more probes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies decision trees. The
endpoint-query search is local. Defined here. -/
def solves {V : Type*} [DecidableEq V] : Nat → Finset (Finset V) → Prop
  | 0,S => S.card≤1
  | d+1,S => S.card≤1 ∨ ∃ v,solves d (S.filter (fun e => v ∈ e)) ∧
      solves d (S.filter (fun e => v ∉ e))

/-- **Only the all-negative spine is retained, with a capacity check on each positive branch.**
At depth $d+1$ a positive branch of at most $d+1$ edges is permitted. The tested
vertex and all of its incident candidates then disappear from the negative branch.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines adaptive tests. The
elimination spine is local. Defined here. -/
def spine {V : Type*} [DecidableEq V] : Nat → Finset (Finset V) → Prop
  | 0,S => S.card≤1
  | d+1,S => S.card≤1 ∨ ∃ v,(S.filter (fun e => v ∈ e)).card≤d+1 ∧
      spine d (S.filter (fun e => v ∉ e))

/-- **The spine recognizes every feasible graph and gives a sharp quadratic edge capacity.**
After a positive answer, the queried vertex is a common endpoint of the remaining
candidate edges, which have distinct outer endpoints. If a single candidate remains,
both endpoints are known. A depth-$d$ tree can distinguish up to
one plus the sum of one through $d$ edges. The upper bound concerns arbitrary
finite simple graphs; for every depth some graph attains it with endpoint probes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives binary input queries.
The endpoint spine and sharp capacity are local. Proved here. -/
theorem capacity (d : Nat) :
    let cap : Nat → Nat := fun k => 1+((List.range k).map Nat.succ).sum
    (∀ {V : Type} [DecidableEq V] (S : Finset (Finset V)),(∀ e ∈ S,e.card=2) →
      (solves d S ↔ spine d S) ∧ (solves d S → S.card≤cap d)) ∧
      ∃ S : Finset (Finset (Nat × Nat)),(∀ e ∈ S,e.card=2) ∧ solves d S ∧ S.card=cap d := by
  classical
  intro cap
  have cs k : cap (k+1)=cap k+(k+1) := by simp [cap,List.range_succ,Nat.add_assoc]
  have positive k : 1≤cap k := by simp [cap]
  have star {V : Type} [DecidableEq V] k (S : Finset (Finset V)) v
      (two : ∀ e ∈ S,e.card=2) (common : ∀ e ∈ S,v ∈ e) : solves k S ↔ S.card≤k+1 := by
    have unique w (ne : w≠v) : (S.filter (fun e => w ∈ e)).card≤1 := by
      apply card_le_one.mpr; intro e em f fm; have eq t (m : t ∈ S) (wmem : w ∈ t) : t={w,v} := by
        symm; apply eq_of_subset_of_card_le
        · intro i im; rcases mem_insert.mp im with rfl|im
          · exact wmem
          · obtain rfl := mem_singleton.mp im; exact common _ m
        · rw [two _ m,card_pair ne]
      exact (eq _ (mem_filter.mp em).1 (mem_filter.mp em).2).trans
        (eq _ (mem_filter.mp fm).1 (mem_filter.mp fm).2).symm
    induction k generalizing S with
    | zero => rfl
    | succ k ih =>
      constructor
      · rintro (small|⟨w,yes,no⟩); · omega
        by_cases eq : w=v
        · subst w; rw [filter_true_of_mem common] at yes
          have := (ih _ two common unique).1 yes; omega
        · let A := S.filter (fun e => w ∉ e)
          have sub : A ⊆ S := filter_subset ..
          have limit := (ih A (fun e m => two _ (sub m)) (fun e m => common _ (sub m)) (by
            intro u ne; exact (card_le_card (filter_subset_filter _ sub)).trans (unique _ ne))).1 no
          have t := card_filter_add_card_filter_not (s:=S) (fun e => w ∈ e); have := unique _ eq
          change (S.filter (fun e => w ∈ e)).card+A.card=S.card at t; omega
      · intro limit; by_cases small : S.card≤1; · exact Or.inl small
        obtain ⟨e,em⟩ := card_pos.mp (show 0<S.card by omega)
        obtain ⟨w,wm,ne⟩ : ∃ w ∈ e,w≠v := by
          by_contra! h; have sub : e ⊆ {v} := by intro i im; simpa using h i im
          have b := card_le_card sub; rw [two _ em,card_singleton] at b; omega
        let Y := S.filter (fun t => w ∈ t); let N := S.filter (fun t => w ∉ t)
        have y : 0<Y.card := card_pos.mpr ⟨e,mem_filter.mpr ⟨em,wm⟩⟩
        have t := card_filter_add_card_filter_not (s:=S) (fun t => w ∈ t)
        change Y.card+N.card=S.card at t
        have go (A : Finset (Finset V)) (sub : A ⊆ S) (lim : A.card≤k+1) : solves k A :=
          (ih A (fun e m => two _ (sub m)) (fun e m => common _ (sub m)) (fun u ne =>
            (card_le_card (filter_subset_filter _ sub)).trans (unique _ ne))).2 lim
        have smallY : Y.card≤1 := unique _ ne
        exact Or.inr ⟨w,go Y (filter_subset ..) (by omega),go N (filter_subset ..) (by omega)⟩
  have classify {V : Type} [DecidableEq V] k (S : Finset (Finset V)) (two : ∀ e ∈ S,e.card=2) :
      (solves k S ↔ spine k S) ∧ (solves k S → S.card≤cap k) := by
    induction k generalizing S with
    | zero => exact ⟨Iff.rfl,fun h => h⟩
    | succ k ih =>
      have branch v := star k (S.filter (fun e => v ∈ e)) v
        (fun i m => two i (mem_filter.mp m).1) (fun _ m => (mem_filter.mp m).2)
      have tail v := ih (S.filter (fun e => v ∉ e)) (fun i m => two i (mem_filter.mp m).1)
      constructor
      · simp only [solves,spine,branch,fun v => (tail v).1]
      · rintro (small|⟨v,yes,no⟩); · exact small.trans (positive _)
        rw [cs]; have tot := card_filter_add_card_filter_not (s:=S) (fun e => v ∈ e)
        have y := (branch v).1 yes; have n := (tail v).2 no; omega
  refine ⟨fun S two => classify d S two,?_⟩
  let edge := fun r j : Nat => ({(r,0),(r,j+1)} : Finset (Nat × Nat))
  let graph : Nat → Finset (Finset (Nat × Nat)) := fun k =>
    insert (edge 0 0) ((range k).biUnion (fun r => (range (r+1)).image (edge (r+1))))
  have formed k : ∀ e ∈ graph k,e.card=2 := by
    intro e m; simp only [graph,mem_insert,mem_biUnion,mem_image] at m
    rcases m with rfl|⟨r,_,j,_,rfl⟩ <;> simp [edge]
  have build k : spine k (graph k) ∧ (graph k).card=cap k := by
    induction k with
    | zero => simp [graph,cap,spine]
    | succ k ih =>
      let Y := (range (k+1)).image (edge (k+1))
      have eq : graph (k+1)=graph k ∪ Y := by
        dsimp only [graph,Y]
        rw [range_add_one,biUnion_insert,union_comm (image _ _),insert_union,←range_add_one]
      have old e (m : e ∈ graph k) : (k+1,0) ∉ e := by
        simp only [graph,mem_insert,mem_biUnion,mem_image] at m
        rcases m with rfl|⟨r,rm,j,jm,rfl⟩ <;> simp_all [edge]; omega
      have fresh e (m : e ∈ Y) : (k+1,0) ∈ e := by obtain ⟨j,_,rfl⟩ := mem_image.mp m; simp [edge]
      have sz : Y.card=k+1 := by
        apply (card_image_of_injective _ ?_).trans (card_range _); intro i j eq
        have h : (k+1,i+1) ∈ edge (k+1) j := eq ▸ (by simp [edge]); simpa [edge] using h
      have dis : Disjoint (graph k) Y := disjoint_left.mpr (fun e m n => old e m (fresh e n))
      have yes : (graph (k+1)).filter (fun e => (k+1,0) ∈ e)=Y := by ext e; rw [eq]; simp; grind
      have no : (graph (k+1)).filter (fun e => (k+1,0) ∉ e)=graph k := by
        ext e; rw [eq]; simp; grind
      refine ⟨Or.inr ⟨(k+1,0),by rw [yes,sz],by rw [no]; exact ih.1⟩,?_⟩
      rw [eq,card_union_of_disjoint dis,ih.2,sz,cs]
  exact ⟨graph d,formed d,((classify _ _ (formed d)).1).2 (build d).1,(build d).2⟩

end EdgeSpine
