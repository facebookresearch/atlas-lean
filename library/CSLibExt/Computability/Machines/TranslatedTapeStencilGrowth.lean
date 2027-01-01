/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.Pairwise
import Mathlib.Tactic

/-! # Address growth across repeated translated tape writes -/

@[expose] public section
namespace TapeStencil
open Finset

/-- **The footprint contains all cells written during the first $n$ translated passes.**
A pass at displacement $j$ writes the supplied integer offsets plus $j$. No capacity
or boundary restriction is imposed on the tape.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
addressed tape writes. Defined here. -/
def touched (n : Nat) : List Int → Finset Int
  | [] => ∅ | a::s => Ico a (a+n) ∪ touched n s

/-- **The gap list records successive offset differences in tape cells.** The whole list, its first
offset included, must be nondecreasing for these natural gaps to give physical separations. An empty
tail contributes no gaps.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
tape addresses. Defined here. -/
def gaps (a : Int) : List Int → List Nat
  | [] => [] | b::s => (b-a).toNat::gaps b s

/-- **Each pass adds one plus the unbridged gap count to a nonempty sorted stencil's footprint.**
For a nonempty nondecreasing list of offsets, the exact footprint is the number of passes plus the
sum of adjacent gaps truncated at that number. Thus late passes add just one cell after all gaps
have been bridged. Zero passes touch nothing; an empty stencil stays empty at every pass count.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the tape model. Proved here. -/
theorem growth (a : Int) (s : List Int) (sorted : (a::s).Pairwise (· ≤ ·)) (n : Nat) :
    (∀ x,x ∈ touched n (a::s) ↔ ∃ b ∈ a::s,∃ j : Nat,j<n ∧ x=b+j) ∧
    (touched n (a::s)).card=n+((gaps a s).map (min n)).sum ∧
    (touched (n+1) (a::s)).card=(touched n (a::s)).card+1+(gaps a s).countP (fun d => n<d) ∧
    (touched n []).card=0 := by
  have contains (u : List Int) (m : Nat) (x : Int) : x ∈ touched m u ↔
      ∃ b ∈ u,∃ j : Nat,j<m ∧ x=b+j := by
    induction u with
    | nil => simp [touched]
    | cons b u ih =>
      simp only [touched,mem_union,mem_Ico,ih,List.mem_cons]; constructor
      · rintro (h|h); · exact ⟨b,Or.inl rfl,(x-b).toNat,by omega,by omega⟩
        obtain ⟨c,cm,j,jm,e⟩ := h; exact ⟨c,Or.inr cm,j,jm,e⟩
      · rintro ⟨c,rfl|cm,j,jm,rfl⟩; · left; omega
        exact Or.inr ⟨c,cm,j,jm,rfl⟩
  have size (b : Int) (u : List Int) (ord : (b::u).Pairwise (· ≤ ·)) (m : Nat) :
      (touched m (b::u)).card=m+((gaps b u).map (min m)).sum := by
    induction u generalizing b with
    | nil => simp [touched,gaps,Int.card_Ico]
    | cons c u ih =>
      have bc := (List.pairwise_cons.mp ord).1 c (by simp)
      have rest := (List.pairwise_cons.mp ord).2
      let B := touched m (c::u)
      have low {x} (xB : x ∈ B) : c≤x := by
        obtain ⟨v,vm,j,_,rfl⟩ := (contains _ _ _).1 xB
        have bound := (List.pairwise_cons.mp rest).1
        rcases List.mem_cons.mp vm with rfl|h <;> grind
      have split : touched m (b::c::u)=Ico b (min c (b+m)) ∪ B := by
        ext x; change (x ∈ Ico b (b+m) ∪ B) ↔ _; simp only [mem_union,mem_Ico,lt_min_iff]
        constructor
        · rintro (h|h); · by_cases xc : x<c
                          · exact Or.inl ⟨h.1,xc,h.2⟩
                          · right; apply (contains _ _ _).2
                            exact ⟨c,by simp,(x-c).toNat,by omega,by omega⟩
          exact Or.inr h
        · tauto
      have dis : Disjoint (Ico b (min c (b+m))) B := by
        apply disjoint_left.mpr; intro x inS xB; have := (mem_Ico.mp inS).2; have := low xB; omega
      rw [split,card_union_of_disjoint dis,Int.card_Ico]; change _+(touched m (c::u)).card=_
      rw [ih c rest]; simp only [gaps,List.map_cons,List.sum_cons]; omega
  have inc (l : List Nat) : (l.map (min (n+1))).sum=
      (l.map (min n)).sum+l.countP (fun d => n<d) := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]; split <;> simp_all <;> omega
  exact ⟨contains _ _,size a s sorted n,by rw [size a s sorted,size a s sorted,inc]; omega,rfl⟩

/-- **The entire growth sequence determines precisely the multiset of positive stencil gaps.**
Two nonempty sorted stencils have the same footprint sizes at every pass count exactly
when their positive adjacent spacings agree up to order. Their offset origins and gap
order are not recoverable from these sizes. Repeated offsets contribute no positive gap.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
addressed tape writes. Proved here. -/
theorem inverse (a b : Int) (s t : List Int) (hs : (a::s).Pairwise (· ≤ ·))
    (ht : (b::t).Pairwise (· ≤ ·)) :
    (∀ n,(touched n (a::s)).card=(touched n (b::t)).card) ↔
      ((gaps a s).filter (0<·)).Perm ((gaps b t).filter (0<·)) := by
  let tail (g : List Nat) (n : Nat) := g.countP (fun d => n<d)
  have step (g : List Nat) (n : Nat) : tail g n=tail g (n+1)+g.count (n+1) := by
    induction g with
    | nil => rfl
    | cons d g ih =>
      simp only [tail] at ih; simp only [tail,List.countP_cons,List.count_cons,beq_iff_eq,
        decide_eq_true_eq]; split_ifs <;> omega
  have prune (g : List Nat) (n : Nat) : tail (g.filter (0<·)) n=tail g n := by
    simp only [tail,List.countP_filter]; apply List.countP_congr; intro d _; simp; omega
  constructor
  · intro obs; have eq (n : Nat) : tail (gaps a s) n=tail (gaps b t) n := by
      have l := (growth a s hs n).2.2.1; have r := (growth b t ht n).2.2.1
      rw [obs n,obs (n+1)] at l; dsimp [tail]; omega
    apply List.perm_iff_count.mpr; intro x; cases x with
    | zero =>
      have zero (s : List Nat) : (s.filter (0<·)).count 0=0 := List.count_eq_zero.mpr (by simp)
      rw [zero,zero]
    | succ n => have l := step (gaps a s) n; have r := step (gaps b t) n
                rw [eq n,eq (n+1)] at l
                rw [List.count_filter (by simp),List.count_filter (by simp)]; omega
  · intro perm n; induction n with
    | zero =>
      have emp (x : List Int) : touched 0 x=∅ := by
        induction x with
        | nil => rfl
        | cons u v ih => simp [touched,ih]
      rw [emp,emp]
    | succ n ih =>
      have h := perm.countP_eq (p:=fun d => n<d)
      change tail _ n=tail _ n at h; rw [prune,prune] at h
      rw [(growth a s hs n).2.2.1,(growth b t ht n).2.2.1,ih]; dsimp [tail] at h; omega

end TapeStencil
