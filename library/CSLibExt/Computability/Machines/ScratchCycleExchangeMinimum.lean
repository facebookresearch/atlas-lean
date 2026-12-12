/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Cyclic transfer using a single blank scratch cell -/

@[expose] public section
namespace ScratchCycle

/-- **An exchange writes the held token into a cell and brings its old token to scratch.**
Ordinary cells start with their address as label. The distinguished blank has no label.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
addressed storage. The exchange primitive is local. Defined here. -/
def run {A : Type*} [DecidableEq A] (w : List A) (c : Option A) (m : A → Option A) :
    Option A × (A → Option A) :=
  w.foldl (fun ⟨s,t⟩ a => (t a,Function.update t a s)) (c,m)

/-- **Every cell of a cycle receives the preceding token, including the wrap to the first cell.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
named cells. The cycle postcondition is local. Defined here. -/
def chain {A : Type*} (m : A → Option A) (first prev : A) : List A → Prop
  | [] => m first=some prev
  | a::l => m a=some prev ∧ chain m first a l

/-- **A nontrivial cycle of distinct cell labels costs one exchange beyond the cycle length.**
The first member of the cycle receives the last label, and every later member receives
its predecessor's label. Scratch must again be blank, and every outside cell must keep
its label. Even with arbitrary spare addresses, a shortest script touches no outsider.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text provides
tape cells. The scratch-only cycle distance is local. Proved here. -/
theorem rotate {A : Type*} [DecidableEq A] (a b : A) (l : List A) (nd : (a::b::l).Nodup) :
    let cells := a::b::l
    let good := fun w => let (c,m) := run w none some
                         c=none ∧ chain m a a (b::l) ∧ ∀ i ∉ cells,m i=some i
    good (cells++[a]) ∧ IsLeast {n | ∃ w,good w ∧ w.length=n} (cells.length+1) ∧
      ∀ w,good w → w.length=cells.length+1 → w.toFinset=cells.toFinset := by
  classical
  intro cells good
  have cons (x : A) w c m : run (x::w) c m=run w (m x) (Function.update m x c) := rfl
  have untouched w (c : Option A) (m : A → Option A) i (abs : i ∉ w) : (run w c m).2 i=m i := by
    induction w generalizing c m with
    | nil => rfl
    | cons x xs ih => simp only [List.mem_cons,not_or] at abs
                      rw [cons,ih _ _ abs.2,Function.update_of_ne abs.1]
  have closed (first prev : A) (xs : List A) (m : A → Option A)
      (clean : (first::xs).Nodup) (init : m first=none) (own : ∀ i ∈ xs,m i=some i) :
      let result := run (xs++[first]) (some prev) m
      result.1=none ∧ chain result.2 first prev xs := by
    induction xs generalizing prev m with
    | nil => simp [run,chain,init]
    | cons x xs ih =>
      obtain ⟨no,tail⟩ := List.nodup_cons.mp clean
      obtain ⟨xn,tn⟩ := List.nodup_cons.mp tail
      have xf : x≠first := by intro e; subst x; simp at no
      let m' := Function.update m x (some prev)
      have next :=  ih x m' (List.nodup_cons.mpr ⟨fun h => no (by simp [h]),tn⟩)
        (by simpa [m',xf.symm] using init) (by
          intro i im; have ne : i≠x := fun e => xn (e ▸ im)
          simpa [m',ne] using own i (List.mem_cons_of_mem _ im))
      have ex : run ((x::xs)++[first]) (some prev) m=run (xs++[first]) (some x) m' := by
        change run _ (m x) _=_; rw [own x (by simp)]; rfl
      rw [ex]; have un := untouched (xs++[first]) (some x) m' x (by simp [xn,xf])
      exact ⟨next.1,un.trans (Function.update_self x _ m),next.2⟩
  have ok : good (cells++[a]) := by
    have q := closed a a (b::l) (Function.update some a none) nd (by simp)
      (by intro i im; have ne : i≠a := fun e => (List.nodup_cons.mp nd).1 (e ▸ im); simp [ne])
    refine ⟨q.1,q.2,?_⟩; intro i out
    exact untouched (cells++[a]) none some i (by
      rw [List.mem_append,List.mem_singleton]
      exact not_or.mpr ⟨out,fun e => out (by simp [cells,e])⟩)
  have moved (m : A → Option A) (fit : chain m a a (b::l)) : ∀ i ∈ cells,m i≠some i := by
    have rest (prev : A) (xs : List A) (n : (prev::xs).Nodup) (v : chain m a prev xs) :
        ∀ i ∈ xs,m i≠some i := by
      induction xs generalizing prev with
      | nil => simp
      | cons x xs ih => intro i im; rcases List.mem_cons.mp im with rfl|hm
                        · rw [v.1]; simp only [ne_eq,Option.some.injEq]
                          exact fun e => (List.nodup_cons.mp n).1 (by simp [e])
                        · exact ih _ (List.nodup_cons.mp n).2 v.2 i hm
    have last (prev : A) (xs : List A) (no : a ∉ prev::xs) (v : chain m a prev xs) :
        m a≠some a := by
      induction xs generalizing prev with
      | nil => rw [show m a=some prev from v]; simpa using (show prev≠a by simpa [ne_comm] using no)
      | cons x xs ih => exact ih x (fun e => no (List.mem_cons_of_mem _ e)) v.2
    intro i im; rcases List.mem_cons.mp im with rfl|tail
    · exact last b l (List.nodup_cons.mp nd).1 fit.2
    · exact rest _ _ nd fit i tail
  have size w (v : good w) : cells.toFinset ⊆ w.toFinset ∧ w.toFinset.card+1≤w.length := by
    have incl : cells.toFinset ⊆ w.toFinset := by
      intro i im; simpa only [List.mem_toFinset] using (show i ∈ w by
        by_contra no; exact moved _ v.2.1 i (List.mem_toFinset.mp im) (untouched _ _ _ i no))
    have repeat' : ¬w.Nodup := by
      intro clean; cases w with
      | nil => have m := incl (show a ∈ cells.toFinset by simp [cells]); simp at m
      | cons x xs =>
        have keep := untouched xs (some x) (Function.update some x none) x
          (List.nodup_cons.mp clean).1
        have empty : (run (x::xs) none some).2 x=none := by simpa [cons] using keep
        have full : ∀ i,((run (x::xs) none some).2 i).isSome := by
          intro i; by_cases h : i ∈ cells
          · have covered (prev : A) (ys : List A) (ch : chain (run (x::xs) none some).2 a prev ys) :
                ∀ i ∈ a::ys,((run (x::xs) none some).2 i).isSome := by
              induction ys generalizing prev with
              | nil => intro i m; obtain rfl := List.mem_singleton.mp m
                       simp [show _=some prev from ch]
              | cons y ys ih => intro i m; by_cases eq : i=y
                                · subst i; simp [ch.1]
                                · apply ih y ch.2; simp_all
            exact covered a _ v.2.1 i h
          · have hh : (run (x::xs) none some).2 i=some i := v.2.2 i h
            rw [hh]; rfl
        have bad := full x; simp [empty] at bad
    refine ⟨incl,?_⟩; have h := List.toFinset_card_le w; by_contra! neg
    apply repeat'; apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(w:Multiset A))).mp
    change w.toFinset.card=w.length; omega
  refine ⟨ok,⟨⟨cells++[a],ok,by simp⟩,?_⟩,?_⟩
  · rintro n ⟨w,v,rfl⟩; have ⟨incl,bound⟩ := size w v; have same := Finset.card_le_card incl
    have sc : cells.toFinset.card=cells.length := List.toFinset_card_of_nodup nd; omega
  · intro w v len; have ⟨incl,bound⟩ := size w v
    exact (Finset.eq_of_subset_of_card_le incl (by
      have sc : cells.toFinset.card=cells.length := List.toFinset_card_of_nodup nd; omega)).symm

end ScratchCycle
