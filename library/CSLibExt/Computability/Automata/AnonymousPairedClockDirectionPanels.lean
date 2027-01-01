/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! # Direction calibration with anonymous clock-pair totals -/

@[expose] public section
namespace ClockPanel
open Finset

/-- **Count separated pairs without recording which individual pair separated.**
A panel lists its tracks in successive disjoint pairs. An unmatched last entry
is not queried. Each compared pair starts aligned on tracks sharing the same cyclic
address set of size at least three, so one forward or backward tick on each track
separates the pair exactly for unlike signs.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The anonymous paired report is local. Defined here. -/
def score {I : Type*} (f : I → Bool) : List I → Nat
  | a::b::p => (if f a=f b then 0 else 1)+score f p
  | [] => 0 | [_] => 0

/-- **Two classes of at least two tracks are recovered up to reversal; even full panels
cannot locate a lone dissenter.**
Each panel uses every named track exactly once. Suppose two tracks have opposite
directions and, after removing *any* opposite pair, another opposite pair remains.
Then another direction table agrees on all panel totals exactly if it keeps all
signs or reverses all signs. In contrast, on any even panel a single exceptional
track produces the same total no matter which track it is. No individual pair
outcomes are retained in the data.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
state transitions. The direction-panel inverse and its exception are local. Proved here. -/
theorem identify {I : Type*} [Finite I] [DecidableEq I] (f g : I → Bool)
    (opposed : ∃ a b, f a ≠ f b) (two : ∀ a b, f a ≠ f b → ∃ c d,
      c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ f c ≠ f d) :
    ((∀ p : List I,p.Nodup → (∀ i,i ∈ p) → score f p=score g p) ↔
      (∀ i,g i=f i) ∨ ∀ i,g i=(!f i)) ∧
      (∀ p : List I,p.Nodup → p.length%2=0 → ∀ a ∈ p,score (fun j => decide (j=a)) p=1) := by
  classical
  let := Fintype.ofFinite I
  have flip (p : List I) : score (fun i => !f i) p=score f p := by
    induction p using score.induct with
    | case1 a b p ih => simp [score,ih]
    | case2 => rfl
    | case3 => rfl
  constructor
  · constructor
    · intro eq
      have cross a b (ab : f a≠f b) : g a≠g b := by
        obtain ⟨c,d,ca,cb,da,db,cd⟩ := two a b ab
        have na : a≠b := fun e => ab (congrArg f e)
        have nc : c≠d := fun e => cd (congrArg f e)
        let rest := (univ \ {a,b,c,d}).toList
        have notin : a ∉ rest ∧ b ∉ rest ∧ c ∉ rest ∧ d ∉ rest := by simp [rest]
        have nd := (univ \ {a,b,c,d}).nodup_toList
        have all i : i=a ∨ i=b ∨ i=c ∨ i=d ∨ i ∈ rest := by simp [rest]; tauto
        have p := eq (a::c::b::d::rest) (by simp only [List.nodup_cons,List.mem_cons]; grind)
          (by intro i; simp only [List.mem_cons]; grind)
        have q := eq (a::d::b::c::rest) (by simp only [List.nodup_cons,List.mem_cons]; grind)
          (by intro i; simp only [List.mem_cons]; grind)
        intro same; simp only [score,same] at p q
        have bad (x y u v : Bool) (h : x≠y) (k : u≠v) :
            (if x=u then 0 else 1)+(if y=v then 0 else 1) ≠
              (if x=v then 0 else 1)+(if y=u then 0 else 1) := by decide +revert
        apply bad _ _ _ _ ab cd; omega
      obtain ⟨a,b,ab⟩ := opposed; have e := cross a b ab
      have rel i : (g i=g a) ↔ (f i=f a) := by
        have h1 := cross i a; have h2 := cross i b
        revert h1 h2 e ab; generalize f i=u; generalize f a=v; generalize f b=w
        generalize g i=x; generalize g a=y; generalize g b=z; decide +revert
      by_cases h : g a=f a
      · left; intro i; have t := rel i; rw [h] at t
        revert t; generalize g i=x; generalize f i=y; generalize f a=z; decide +revert
      · right; intro i; have t := rel i; revert h t; generalize g i=x; generalize f i=y
        generalize g a=v; generalize f a=z; decide +revert
    · rintro (g1|g1) p _ _
      · rw [funext g1]
      · rw [funext g1,flip]
  · intro p nd even a mem
    have tally (v : List I) (hn : v.Nodup) (he : v.length%2=0) :
        score (fun j => decide (j=a)) v=v.count a := by
      induction v using score.induct with
      | case1 x y v ih =>
        have h := List.nodup_cons.mp hn; have xy : x≠y := fun eq => h.1 (by simp [eq])
        have ev : v.length%2=0 := by simp only [List.length_cons] at he; omega
        rw [score,ih (List.nodup_cons.mp h.2).2 ev,List.count_cons,List.count_cons]
        by_cases xa : x=a <;> by_cases ya : y=a <;> simp_all [beq_iff_eq] <;> omega
      | case2 => rfl
      | case3 => simp_all
    rw [tally p nd even]; exact (List.count_eq_one_of_mem nd mem)

end ClockPanel
