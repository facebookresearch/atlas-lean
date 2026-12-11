/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Infix
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # The exact increase in distinct factors under a one-letter extension -/

@[expose] public section
namespace NewFactors

/-- **Enumerate the different contiguous factors of a finite word.**
Retain the empty factor. On prepending a letter the old word still occurs as a suffix,
and the only additional candidates are prefixes starting at the new letter. A finite
set forgets repeated occurrences, even when the same prefix also occurs farther right.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 1(c) and 3, p. 8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This realizes the
boundary decomposition in the single-letter case. -/
def factors {A : Type*} [DecidableEq A] : List A → Finset (List A)
  | [] => {[]}
  | a::w => (a::w).inits.toFinset ∪ factors w

/-- **Measure the longest new prefix already occurring in the previous word.**
Test every legal prefix length of the enlarged word. The longest previous match is
well defined even if the fresh letter never appeared before, because length zero matches.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 1(c) and 3, p. 8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This statistic
refines the distinct-substring upper bound in the exercise. -/
def overlap {A : Type*} [DecidableEq A] (a : A) (w : List A) : Nat :=
  ((Finset.range ((a::w).length+1)).filter (fun k => (a::w).take k ∈ factors w)).sup id

/-- **All genuinely new factors are successive prefixes above the previous-match cutoff.**
For a finite word $w$ and prepended letter $a$, if $L$ is the longest prefix of $aw$
already occurring in $w$, the number of distinct factors increases by $|aw|-L$. More
precisely the new set consists of exactly one prefix of each length strictly above $L$
through $|aw|$. Counting or omitting the empty factor gives the same increase.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 1(c) and 3, p. 8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source asks for
a substring bound and a decomposition at a cut. The exact one-letter increment here uses
downward closure of previously occurring prefix lengths. -/
theorem growth {A : Type*} [DecidableEq A] (a : A) (w : List A) :
    let W := a::w; let L := overlap a w
    (∀ t x : List A, x ∈ factors t ↔ x <:+: t) ∧
    factors W \ factors w = (Finset.Ioc L W.length).image (fun k => W.take k) ∧
    (factors W).card=(factors w).card+(W.length-L) := by
  intro W L
  have meaning (t x : List A) : x ∈ factors t ↔ x <:+: t := by
    induction t with
    | nil => simp [factors]
    | cons b t ih =>
      rw [factors,Finset.mem_union,List.mem_toFinset,List.mem_inits,ih,List.infix_cons_iff]
  let S := (Finset.range (W.length+1)).filter (fun k => W.take k ∈ factors w)
  have zero : 0 ∈ S := by simp [S,meaning]
  have le (i) (h : i ∈ S) : i ≤ L := Finset.le_sup (f:=id) h
  have hi : L ∈ S := by
    have h := Finset.max'_mem S ⟨0,zero⟩
    have e : L=S.max' ⟨0,zero⟩ := le_antisymm
      (Finset.sup_le (fun i m => Finset.le_max' _ _ m)) (le _ h)
    rwa [e]
  have old (k : Nat) (h : k ≤ W.length) : W.take k ∈ factors w ↔ k ≤ L := by
    constructor
    · intro m; exact le k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),m⟩)
    · intro kL; have m := (Finset.mem_filter.mp hi).2
      apply (meaning ..).2
      exact ((List.take_isPrefix_take.mpr (Or.inl kL)).isInfix).trans ((meaning ..).1 m)
  have setEq : factors W \ factors w = (Finset.Ioc L W.length).image (fun k => W.take k) := by
    ext x; simp only [Finset.mem_sdiff,Finset.mem_image,Finset.mem_Ioc]
    constructor
    · rintro ⟨hx,no⟩; have pre : x <+: W := by
        have dis : x ∈ W.inits.toFinset ∨ x ∈ factors w := Finset.mem_union.mp hx
        exact (List.mem_inits x W).1 (List.mem_toFinset.mp (dis.resolve_right no))
      have bound := pre.length_le; have e := List.prefix_iff_eq_take.mp pre
      exact ⟨x.length,⟨by by_contra! z; exact no (e ▸ (old _ bound).2 z),bound⟩,e.symm⟩
    · rintro ⟨k,⟨lt,b⟩,rfl⟩; exact ⟨(meaning ..).2 (List.take_prefix ..).isInfix,
        fun m => (not_le.mpr lt) ((old k b).1 m)⟩
  have incl : factors w ⊆ factors W := by intro x hx; exact Finset.mem_union_right _ hx
  have inj : Set.InjOn (fun k => W.take k) (Finset.Ioc L W.length) := by
    intro i hi j hj e; have h := congrArg List.length e
    simpa [List.length_take,Nat.min_eq_left (Finset.mem_Ioc.mp hi).2,
      Nat.min_eq_left (Finset.mem_Ioc.mp hj).2] using h
  have card := Finset.card_sdiff_add_card_eq_card incl
  rw [setEq,Finset.card_image_of_injOn inj,Nat.card_Ioc] at card
  exact ⟨meaning,setEq,by omega⟩

end NewFactors
