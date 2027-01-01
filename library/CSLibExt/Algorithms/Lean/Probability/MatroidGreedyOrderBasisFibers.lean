/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import CSLibExt.Algorithms.Lean.Greedy.MatroidGreedy
import Mathlib.Tactic

/-! # Complete priority orders for a prescribed greedy basis -/

@[expose] public section
namespace BasisOrder
open Finset

open scoped Classical in
/-- **Greedy scans each list position once (each named element once for a permutation) and
preserves independence at each acceptance.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite computation
paths. The priority scan uses `matroidGreedyScan` and retains its result. -/
noncomputable def run {I : Type*} [DecidableEq I] (M : Matroid I) (S : Finset I) :
    List I → Finset I := fun w =>
  (Cslib.Algorithms.Lean.TimeM.matroidGreedyScan
    (fun T => decide (M.Indep (T : Set I))) S w).ret

@[simp] private lemma run_nil {I : Type*} [DecidableEq I] (M : Matroid I) (S : Finset I) :
    run M S [] = S := by
  simp [run, Cslib.Algorithms.Lean.TimeM.matroidGreedyScan]

open scoped Classical in
@[simp] private lemma run_cons {I : Type*} [DecidableEq I] (M : Matroid I) (S : Finset I)
    (x : I) (w : List I) : run M S (x :: w) =
      run M (if M.Indep (insert x (S : Set I)) then insert x S else S) w := by
  by_cases h : M.Indep (insert x (S : Set I)) <;>
    simp [run, Cslib.Algorithms.Lean.TimeM.matroidGreedyScan, h]

/-- **An outsider is ready only after all other elements of its fundamental circuit have appeared.**
A target-basis element has no predecessor constraint. The seen set contains just the
basis elements already visited, not rejected outsiders.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite choices. The
circuit precedence relation is local. Defined here. -/
def Ready {I : Type*} (M : Matroid I) (B S : Finset I) (x : I) :=
  x ∈ B ∨ M.fundCircuit x (B : Set I) ⊆ insert x (S : Set I)

/-- **Admissible orders enforce the circuit precedence tests at every prefix.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite computation
paths. Defined here. -/
def Ordered {I : Type*} [DecidableEq I] (M : Matroid I) (B S : Finset I) : List I → Prop
  | [] => True | x::w => Ready M B S x ∧ Ordered M B (if x ∈ B then insert x S else S) w

open scoped Classical in
/-- **The order numerator sums over ready next elements, deleting each from the unused set.**
The empty schedule has one completion only when no name remains. A loop has no
other circuit element to wait for.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite random choices.
The counting rule is local. Defined here. -/
noncomputable def ways {I : Type*} [DecidableEq I] (M : Matroid I) (B : Finset I) :
    Nat → Finset I → Finset I → Nat
  | 0,_,U => if U=∅ then 1 else 0
  | k+1,S,U => ∑ x ∈ U.filter (Ready M B S),ways M B k (if x ∈ B then insert x S else S) (U.erase x)

open scoped Classical in
/-- **The entire greedy-basis fiber consists exactly of the circuit-compatible named orders.**
A blocked insertion into a subset of the target basis already contains its unique
fundamental circuit. An outsider accepted prematurely cannot disappear from the
result. Conversely all required rejections and acceptances occur on any order
respecting the constraints. The recurrence counts complete priority permutations,
so dividing by the ground-set factorial gives the uniform-order probability.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives finite probabilistic
paths. The matroid order classification is local. Proved here. -/
theorem fiber {I : Type*} [Finite I] [DecidableEq I] (M : Matroid I) (B : Finset I)
    (base : M.IsBase (B : Set I)) :
    let G := M.E.toFinite.toFinset
    (∀ w : List I,w.Nodup → w.toFinset=G → (run M ∅ w=B ↔ Ordered M B ∅ w)) ∧
      ∃ W : Finset (List I),(∀ w,w ∈ W ↔ w.Nodup ∧ w.toFinset=G ∧ run M ∅ w=B) ∧
        W.card=ways M B G.card ∅ G := by
  classical
  let _ := Fintype.ofFinite I
  intro G
  have retain (S : Finset I) (w) : S ⊆ run M S w := by
    induction w generalizing S with
    | nil => rfl
    | cons x w ih => rw [run_cons]; split_ifs <;>
                     first | exact (subset_insert ..).trans (ih _) | exact ih _
  have block {S : Finset I} (sub : S ⊆ B) {x} (ground : x ∈ M.E) (out : x ∉ B) :
      (¬M.Indep (insert x (S : Set I))) ↔ Ready M B S x := by
    have gs : insert x (S : Set I) ⊆ M.E :=
      Set.insert_subset ground (fun _ m => base.subset_ground (sub m))
    simp only [Ready,out,false_or]; constructor
    · intro no; obtain ⟨C,m,c⟩ := ((M.not_indep_iff gs).1 no).exists_isCircuit_subset
      rwa [←c.eq_fundCircuit_of_subset base.indep (m.trans (Set.insert_subset_insert sub))]
    · intro m h; exact (base.fundCircuit_isCircuit ground out).not_indep (h.subset m)
  have law (S : Finset I) (w) (sub : S ⊆ B) (inG : w.toFinset ⊆ G) (rest : B ⊆ S ∪ w.toFinset) :
      run M S w=B ↔ Ordered M B S w := by
    induction w generalizing S with
    | nil => simp only [run_nil,Ordered,iff_true]; exact Subset.antisymm sub (by simpa using rest)
    | cons x w ih =>
      have m : x ∈ M.E := by have e := inG (show x ∈ (x::w).toFinset by simp); simpa [G] using e
      have after : w.toFinset ⊆ G := fun i im => inG (by simp [List.toFinset_cons,im])
      rw [run_cons,Ordered]; by_cases xb : x ∈ B
      · have s : insert x S ⊆ B := insert_subset xb sub
        have ok : M.Indep (insert x (S : Set I)) :=
          base.indep.subset (Set.insert_subset xb (fun _ h => sub h))
        have left : B ⊆ insert x S ∪ w.toFinset := by
          simpa [List.toFinset_cons,union_insert] using rest
        rw [ite_eq_left ok,ite_eq_left xb,ih _ s after left]
        simp [Ready,xb]
      · rw [ite_eq_right xb]; have left : B ⊆ S ∪ w.toFinset := by
          intro y ym; have z := rest ym
          simp only [List.toFinset_cons,mem_union,mem_insert] at z ⊢; grind
        by_cases ok : M.Indep (insert x (S : Set I))
        · rw [ite_eq_left ok]; have notReady := mt (block sub m xb).2 (not_not.mpr ok)
          have cannot : run M (insert x S) w≠B := by
            intro eq; exact xb (eq ▸ retain _ w (mem_insert_self ..))
          simp [notReady,cannot]
        · rw [ite_eq_right ok,ih _ sub after left]; simp [(block sub m xb).1 ok]
  have full (w : List I) (all' : w.toFinset=G) := law ∅ w (empty_subset B)
    (by rw [all']) (by
      intro i im; have ground := base.subset_ground im
      simpa [all',G] using ground)
  have count (k) (U S : Finset I) : ∃ W : Finset (List I),
      (∀ w,w ∈ W ↔ w.Nodup ∧ w.toFinset=U ∧ w.length=k ∧ Ordered M B S w) ∧
      W.card=ways M B k S U := by
    induction k generalizing U S with
    | zero => refine ⟨if U=∅ then {[]} else ∅,?_,?_⟩
              · intro w; by_cases e : U=∅ <;> cases w <;> simp [e,eq_comm,Ordered]
              · by_cases e : U=∅ <;> simp [ways,e]
    | succ k ih =>
      let K := U.filter (Ready M B S); let add (x) := if x ∈ B then insert x S else S
      let W (x) := (ih (U.erase x) (add x)).choose
      have spec x := (ih (U.erase x) (add x)).choose_spec
      refine ⟨K.biUnion (fun x => (W x).image (x::·)),?_,?_⟩
      · intro w; cases w with
        | nil => simp
        | cons x w =>
          simp only [mem_biUnion,mem_image,List.cons.injEq]; constructor
          · rintro ⟨i,im,l,lm,rfl,rfl⟩; obtain ⟨m,ready⟩ := mem_filter.mp im
            obtain ⟨nd,ls,len,ok⟩ := ((spec i).1 l).1 lm
            have no : i ∉ l := by
              intro h; have v := List.mem_toFinset.mpr h; rw [ls] at v; simp at v
            exact ⟨List.nodup_cons.mpr ⟨no,nd⟩,by simp [ls,insert_erase m],by simp [len],ready,ok⟩
          · rintro ⟨nd,eq,len,ready,ok⟩; have m : x ∈ U := eq ▸ by simp
            refine ⟨x,mem_filter.mpr ⟨m,ready⟩,w,((spec x).1 w).2 ?_,rfl,rfl⟩
            refine ⟨(List.nodup_cons.mp nd).2,?_,by simpa using len,ok⟩
            rw [←eq,List.toFinset_cons,erase_insert (by simpa using (List.nodup_cons.mp nd).1)]
      · rw [card_biUnion]; rotate_left
        · intro x _ y _ ne; apply disjoint_left.mpr; intro w wm wn
          obtain ⟨v,_,rfl⟩ := mem_image.mp wm
          obtain ⟨t,_,e⟩ := mem_image.mp wn; exact ne (List.cons.inj e).1.symm
        simp only [card_image_of_injective _ List.cons_injective,ways]
        exact sum_congr rfl (fun x _ => (spec x).2)
  obtain ⟨W,e,n⟩ := count G.card G ∅; refine ⟨fun w _ h => full w h,W,?_,n⟩; intro w
  rw [e]; constructor
  · rintro ⟨nd,eq,_,ok⟩; exact ⟨nd,eq,(full _ eq).2 ok⟩
  · rintro ⟨nd,eq,ok⟩; exact ⟨nd,eq,by rw [←eq,List.toFinset_card_of_nodup nd],(full _ eq).1 ok⟩

end BasisOrder
