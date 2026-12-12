/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Sublists
import Mathlib.Tactic

/-! # A sparse family of scattered-word measurements that recovers a binary word -/

@[expose] public section
namespace GapMoment
open Finset

/-- **A measurement counts index selections spelling $j$ zeroes followed by one final one.**
A spelling contributes once for every embedding, not merely once when present.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word subsequences. Defined here. -/
def moment (w : List Bool) (j : Nat) := w.sublists.count (List.replicate j false++[true])

/-- **The word with $n$ zeroes has $g(i)$ ones in its gap following exactly $i$ zeroes.**
Gap zero comes before the first zero and gap $n$ after the last one. Values of the
profile beyond $n$ are ignored.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
indexed words. Defined here. -/
def spell (g : Nat → Nat) : Nat → List Bool
  | 0 => List.replicate (g 0) true
  | k+1 => spell g k++false::List.replicate (g (k+1)) true

private theorem appendCount (w : List Bool) (b : Bool) (u : List Bool) :
    ((w++[b]).sublists.count (u++[b]))=w.sublists.count (u++[b])+w.sublists.count u := by
  rw [List.sublists_concat,List.count_append]; congr 1
  exact List.count_map_of_injective _ (·++[b]) (fun _ _ h => List.append_cancel_right h) u

private theorem missCount (w u : List Bool) (a b : Bool) (ne : a ≠ b) :
    ((w++[a]).sublists.count (u++[b]))=w.sublists.count (u++[b]) := by
  rw [List.sublists_concat,List.count_append]; suffices
    (w.sublists.map (·++[a])).count (u++[b])=0 by omega
  apply List.count_eq_zero.mpr; intro m; obtain ⟨v,_,e⟩ := List.mem_map.mp m
  have := congrArg List.getLast? e; simp [ne] at this

private theorem emptyCount (w : List Bool) : w.sublists.count []=1 := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
    rw [List.sublists_concat,List.count_append,ih]
    simp [List.count_eq_zero,List.mem_map]

private theorem zeros (w : List Bool) (j : Nat) :
    w.sublists.count (List.replicate j false)=(w.count false).choose j := by
  induction w using List.reverseRecOn generalizing j with
  | nil => cases j <;> simp
  | append_singleton w b ih =>
    cases j with
    | zero => rw [List.replicate_zero,emptyCount]; simp
    | succ j => rw [List.replicate_succ']; cases b with
      | true => rw [missCount _ _ _ _ (by decide)]; simpa [List.replicate_succ'] using ih (j+1)
      | false => rw [appendCount,←List.replicate_succ',ih,ih]; simp [Nat.choose_succ_succ,add_comm]

private theorem addOnes (w : List Bool) (k j : Nat) :
    moment (w++List.replicate k true) j=moment w j+k*(w.count false).choose j := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ',←List.append_assoc]; unfold moment at ih ⊢
                 rw [appendCount,ih,zeros]; simp [Nat.succ_mul,List.count_replicate]; omega

/-- **The zero count and all one-terminal measurements through that count recover the word.**
For a binary word with $n$ zeroes each measurement is a binomial moment of its gap
populations. Data are realizable exactly when they are the indicated transform of
nonnegative integer populations. These populations are unique through gap $n$, and
there is then exactly one word. This includes $n=0$ and the empty word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deletion-based subsequences. Proved here. -/
theorem recover (n : Nat) (m : Nat → Nat) :
    let obs := fun w : List Bool => w.count false=n ∧ ∀ j≤n,moment w j=m j
    let fits := fun g : Nat → Nat => ∀ j≤n,(∑ i ∈ range (n+1),g i*i.choose j)=m j
    ((∃ w,obs w) ↔ ∃ g,fits g) ∧ (∀ g,fits g → obs (spell g n)) ∧
    (∀ g h,fits g → fits h → ∀ i≤n,g i=h i) ∧ ∀ w v,obs w → obs v → w=v := by
  intro obs fits
  have count (g) (k) : (spell g k).count false=k := by
    induction k <;> simp_all [spell,List.count_replicate]
  have sum (g) (k j) : moment (spell g k) j=∑ i ∈ range (k+1),g i*i.choose j := by
    induction k with
    | zero => have e := addOnes [] (g 0) j; simpa [spell,moment] using e
    | succ k ih => change moment (spell g k++false::List.replicate _ true) j=_
                   rw [show spell g k++false::List.replicate (g (k+1)) true=
                     (spell g k++[false])++List.replicate (g (k+1)) true by simp,
                     addOnes,sum_range_succ]
                   have e : moment (spell g k++[false]) j=moment (spell g k) j :=
                     missCount (spell g k) (List.replicate j false) false true (by decide)
                   rw [e,ih]; simp [count]
  have cong (g h : Nat → Nat) (k) (eq : ∀ i≤k,g i=h i) : spell g k=spell h k := by
    induction k with
    | zero => simp [spell,eq 0 le_rfl]
    | succ k ih => rw [spell,spell,eq _ le_rfl,ih (fun i hi => eq i (by omega))]
  have extendLast (k) (g h : Nat → Nat) (end' : h k=g k+1) (keep : ∀ i<k,g i=h i) :
      spell g k++[true]=spell h k := by
    cases k with
    | zero => simp [spell,end',List.replicate_succ']
    | succ k => rw [spell,spell,←cong g h k (fun i le => keep i (by omega)),end']
                simp [List.replicate_succ',List.append_assoc]
  have encode (w : List Bool) : ∃ g,w=spell g (w.count false) := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨fun _ => 0,rfl⟩
    | append_singleton w b ih =>
      obtain ⟨g,e⟩ := ih; let k := w.count false
      cases b with
      | false => let h (i : Nat) := if i=k+1 then 0 else g i
                 refine ⟨h,?_⟩; simp only [List.count_append,List.count_cons_self,List.count_nil]
                 change w++[false]=spell h (k+1)
                 rw [spell,←cong g h k (by intro i le; simp [h,show i≠k+1 by omega])]
                 simp [h,←e,k]
      | true => let h (i : Nat) := if i=k then g i+1 else g i
                refine ⟨h,?_⟩
                simp only [List.count_append,show [true].count false=0 by decide,Nat.add_zero]
                change w++[true]=spell h k; change w=spell g k at e; rw [e]
                apply extendLast; · simp [h]
                intro i le; simp [h,show i≠k by omega]
  have unique (g h) (eg : fits g) (eh : fits h) (k) (kn : k≤n) : g k=h k := by
    induction d : n-k using Nat.strong_induction_on generalizing k with | ind d ih =>
      have kt : k ∈ range (n+1) := mem_range.mpr (by omega)
      have eq (i) (im : i ∈ (range (n+1)).erase k) : g i*i.choose k=h i*i.choose k := by
        obtain ⟨ne,b⟩ := mem_erase.mp im; have le := mem_range.mp b
        rcases lt_or_gt_of_ne ne with lt|gt
        · simp [Nat.choose_eq_zero_of_lt lt]
        · rw [ih _ (by omega) i (by omega) rfl]
      have t := sum_congr rfl eq; have e := (eg k kn).trans (eh k kn).symm
      have a := add_sum_erase _ (fun i => g i*i.choose k) kt
      have b := add_sum_erase _ (fun i => h i*i.choose k) kt
      simp only [Nat.choose_self,mul_one] at a b; omega
  have realize (g) (h : fits g) : obs (spell g n) := ⟨count ..,fun j le => (sum ..).trans (h j le)⟩
  have ext (w) (h : obs w) : ∃ g,fits g ∧ w=spell g n := by
    obtain ⟨g,e⟩ := encode w; rw [h.1] at e
    exact ⟨g,fun j le => (sum ..).symm.trans (e ▸ h.2 j le),e⟩
  refine ⟨⟨fun ⟨w,h⟩ => (ext w h).imp (fun _ z => z.1),fun ⟨g,h⟩ => ⟨_,realize g h⟩⟩,
    realize,unique,?_⟩
  rintro w v h t; obtain ⟨g,fg,rfl⟩ := ext w h; obtain ⟨a,fa,rfl⟩ := ext v t
  exact cong _ _ _ (unique _ _ fg fa)

end GapMoment
