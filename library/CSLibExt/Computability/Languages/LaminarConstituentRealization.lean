/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # Realizing interval constraints as constituents of a binary parse -/

@[expose] public section
namespace SpanParse
open Finset

/-- **A parse on a half-open interval has singleton leaves and splits at an internal cut.**
The indices enforce the original leaf order; no node can have zero width.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes ordered binary parse trees. Defined here. -/
inductive Parse : Nat → Nat → Type where
  | tip (a : Nat) : Parse a (a+1)
  | fork {a k b} (l : Parse a k) (r : Parse k b) : Parse a b

/-- **The constituent family contains the half-open span of every node, including leaves.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the ordered terminal yield. Defined here. -/
def spans {a b} : Parse a b → Finset (Nat × Nat)
  | .tip i => {(i,i+1)} | .fork (a:=i) (b:=j) l r => insert (i,j) (spans l ∪ spans r)

/-- **Two spans are compatible if they are disjoint or one contains the other.**
Intervals that only meet at their common endpoint are disjoint.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the ordered positions of terminal symbols. Defined here. -/
def Fits (u v : Nat × Nat) :=
  u.2≤v.1 ∨ v.2≤u.1 ∨ (u.1≤v.1 ∧ v.2≤u.2) ∨ (v.1≤u.1 ∧ u.2≤v.2)

/-- **On a nonempty yield, finite families of nonempty in-range spans occur iff compatible.**
On a nonempty yield interval $[a,b)$ every finite family of nonempty in-range spans
occurs in one ordered full binary shape exactly when its members are pairwise compatible.
Unrequested leaves and forks are permitted, so the realizing tree need not be unique.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the full binary parse model. Proved here. -/
theorem realize (a b : Nat) (ab : a < b) (S : Finset (Nat × Nat)) :
    (∃ t : Parse a b,S ⊆ spans t) ↔
    (∀ u ∈ S,a≤u.1 ∧ u.1<u.2 ∧ u.2≤b) ∧ ∀ u ∈ S,∀ v ∈ S,Fits u v := by
  have extent {i j} (t : Parse i j) : i<j := by induction t <;> omega
  have valid {i j} (t : Parse i j) (u) (h : u ∈ spans t) : i≤u.1 ∧ u.1<u.2 ∧ u.2≤j := by
    induction t with
    | tip x => simp [spans] at h; subst u; simp
    | fork l r il ir => have L := extent l; have R := extent r
                        simp only [spans,mem_insert,mem_union] at h
                        rcases h with rfl|m|m
                        · simp; omega
                        · have := il m; omega
                        · have := ir m; omega
  have pairwise {i j} (t : Parse i j) (u v) (um : u ∈ spans t) (vm : v ∈ spans t) : Fits u v := by
    induction t with
    | tip x => simp [spans] at um vm; subst u; subst v; simp [Fits]
    | @fork a k b l r il ir =>
      have L := extent l; have R := extent r; simp only [spans,mem_insert,mem_union] at um vm
      rcases um with rfl|ul|ur <;> rcases vm with rfl|vl|vr
      all_goals try first | exact il ul vl | exact ir ur vr
      all_goals try have hu := valid l _ ul
      all_goals try have hu := valid r _ ur
      all_goals try have hv := valid l _ vl
      all_goals try have hv := valid r _ vr
      all_goals unfold Fits; try dsimp
      all_goals omega
  constructor
  · rintro ⟨t,h⟩; exact ⟨fun _ m => valid t _ (h m),fun _ m _ n => pairwise t _ _ (h m) (h n)⟩
  · rintro ⟨inRange,lam⟩
    generalize len : b-a=n at *; induction n using Nat.strong_induction_on generalizing a b S with
    | ind n ih =>
      by_cases one : b=a+1
      · subst b; refine ⟨.tip a,?_⟩; intro u m; have := inRange u m
        apply mem_singleton.mpr; exact Prod.ext (by omega) (by omega)
      · let candidates := insert (a+1) ((S.filter (fun p => p.1=a ∧ p.2<b)).image Prod.snd)
        have ne : candidates.Nonempty := ⟨_,mem_insert_self ..⟩; let k := candidates.max' ne
        have ak : a+1≤k := le_max' _ _ (mem_insert_self ..)
        have pick := max'_mem candidates ne; change k ∈ candidates at pick
        have kb : k<b := by rcases mem_insert.mp pick with eq|m; · omega
                            obtain ⟨u,um,e⟩ := mem_image.mp m; have := (mem_filter.mp um).2.2; omega
        have sides (u) (m : u ∈ S) : u=(a,b) ∨ u.2≤k ∨ k≤u.1 := by
          obtain ⟨left,pos,right⟩ := inRange u m; by_cases root : u=(a,b); · exact Or.inl root
          right; by_cases start : u.1=a
          · left; have stop : u.2<b := by by_contra! h; exact root (Prod.ext start (by omega))
            exact le_max' candidates u.2 (mem_insert_of_mem
              (mem_image.mpr ⟨u,mem_filter.mpr ⟨m,start,stop⟩,rfl⟩))
          · rcases mem_insert.mp pick with eq|hit; · omega
            obtain ⟨v,vm,ve⟩ := mem_image.mp hit; obtain ⟨vs,vl,vr⟩ := mem_filter.mp vm
            have ok := lam u m v vs; unfold Fits at ok; omega
        let L := S.filter (fun u => u.2≤k); let R := S.filter (fun u => k≤u.1)
        obtain ⟨lt,hl⟩ := ih (k-a) (by omega) a k (by omega) L
          (fun u um => ⟨(inRange _ (mem_filter.mp um).1).1,(inRange _ (mem_filter.mp um).1).2.1,
            (mem_filter.mp um).2⟩)
          (fun _ m _ n => lam _ (mem_filter.mp m).1 _ (mem_filter.mp n).1) rfl
        obtain ⟨rt,hr⟩ := ih (b-k) (by omega) k b kb R
          (fun u um => ⟨(mem_filter.mp um).2,(inRange _ (mem_filter.mp um).1).2⟩)
          (fun _ m _ n => lam _ (mem_filter.mp m).1 _ (mem_filter.mp n).1) rfl
        refine ⟨.fork lt rt,?_⟩; intro u m; simp only [spans,mem_insert,mem_union]
        rcases sides u m with e|l|r
        · exact Or.inl e
        · exact Or.inr (Or.inl (hl (mem_filter.mpr ⟨m,l⟩)))
        · exact Or.inr (Or.inr (hr (mem_filter.mpr ⟨m,r⟩)))

end SpanParse
