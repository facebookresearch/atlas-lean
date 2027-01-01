/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Price of forcing two binary words to coincide -/

@[expose] public section
namespace PrefixClone
open Finset

/-- **A pair monitor returns its first differing coordinate, capped at the word length.**
Bits beyond the public length have no effect; the length itself means that
no disagreement was seen.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
prefixes of words. The capped monitor is local. Defined here. -/
def report {I : Type*} (x : I → Nat → Bool) (n : Nat) (a b : I) : Nat :=
  Nat.find (show ∃ k,k=n ∨ x a k≠x b k from ⟨n,Or.inl rfl⟩)

private theorem cutoff {I : Type*} (x : I → Nat → Bool) n (a b : I) :
    let r := report x n a b
    r ≤ n ∧ (∀ k < r, x a k = x b k) ∧ (r < n → x a r ≠ x b r) := by
  intro r; have lo : r≤n := Nat.find_min' _ (Or.inl rfl)
  refine ⟨lo,?_,?_⟩
  · intro k h; by_contra neq; exact Nat.find_min _ h (Or.inr neq)
  · intro h; have got : r=n ∨ x a r≠x b r :=
      Nat.find_spec (show ∃ k,k=n ∨ x a k≠x b k from ⟨n,Or.inl rfl⟩)
    exact got.resolve_left h.ne

private theorem atCut {I : Type*} (x : I → Nat → Bool) n (a b : I) k (kn : k ≤ n)
    (pre : ∀ j < k, x a j = x b j) (stop : k = n ∨ x a k ≠ x b k) : report x n a b = k := by
  have c:=cutoff x n a b; apply le_antisymm (Nat.find_min' _ stop); by_contra! lt
  exact c.2.2 (lt.trans_le kn) (pre _ lt)

/-- **The cost of increasing a pair's common prefix is already the cost of a complete clone.**
There are finitely many priced monitors. The words have equal public length
and the target pair currently disagrees.
A report is active when its reference words agree up to the first target
mismatch. A subset separating the targets loses exactly the active reports
crossing it. Any rival that lengthens the target prefix permits such a cut at
no greater cost. Conversely the cut gives a rival with identical target words,
including when the monitors are incomplete, repeated or of zero price.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary words and prefixes. The price plateau is local. Proved here. -/
theorem plateau {I J : Type*} [Fintype J] (x : I → Nat → Bool) (n : Nat) (a b : I)
    (split : report x n a b < n) (s t : J → I) (fee : J → Nat) (B : Nat) :
    let r := report x n a b
    let lost := fun y : I → Nat → Bool => ∑ j,
      if report y n (s j) (t j)=report x n (s j) (t j) then 0 else fee j
    let price := fun w : I → Bool => ∑ j,
      if r ≤ report x n (s j) (t j) ∧ w (s j) ≠ w (t j) then fee j else 0
    ((∃ y,r < report y n a b ∧ lost y ≤ B) ↔ (∃ w,w a ≠ w b ∧ price w ≤ B)) ∧
      ∀ w : I → Bool,w a ≠ w b → ∃ y,(∀ k < n,y a k=y b k) ∧
        ∀ j,report y n (s j) (t j) ≠ report x n (s j) (t j) ↔
          r ≤ report x n (s j) (t j) ∧ w (s j) ≠ w (t j) := by
  classical
  intro r lost price; have tag:=cutoff x n a b
  have togg (i j a b : Bool) : ((i ^^ a) = (j ^^ b)) ↔ ((i=j) ↔ (a=b)) := by decide +revert
  have make (w : I → Bool) (different : w a≠w b) : ∃ y : I → Nat → Bool,
      (∀ k<n,y a k=y b k) ∧ ∀ i j,report y n i j≠report x n i j ↔
        r≤report x n i j ∧ w i≠w j := by
    let y:=fun i k => x i k ^^ (w i && (x a k ^^ x b k))
    have coord i j k : (y i k=y j k) ↔
        ((x i k=x j k) ↔ (w i && (x a k ^^ x b k))=(w j && (x a k ^^ x b k))) := togg ..
    have before i k (kr : k<r) : y i k=x i k := by simp [y,tag.2.1 k kr]
    refine ⟨y,?_,?_⟩
    · intro k _; rw [coord]; revert different; cases w a <;> cases w b <;>
        cases x a k <;> cases x b k <;> decide
    · intro i j; let l:=report x n i j; have orig:=cutoff x n i j; have alt:=cutoff y n i j
      by_cases cross : r≤l ∧ w i≠w j
      · refine iff_of_true ?_ cross; intro eq
        have sameAt : (x i r=x j r) ↔ (y i r=y j r) := by
          rcases lt_or_eq_of_le cross.1 with lt|e
          · exact iff_of_true (orig.2.1 r lt) (alt.2.1 r (eq ▸ lt))
          · have z : report y n i j=r := eq.trans e.symm
            have o : report x n i j=r := e.symm
            have q:=orig.2.2 (o ▸ split); have s:=alt.2.2 (z ▸ split)
            rw [o] at q; rw [z] at s; exact iff_of_false q s
        have atBit : (x a r ^^ x b r) = true := by
          have no : x a r≠x b r := tag.2.2 split
          revert no; cases x a r <;> cases x b r <;> decide
        have rel:=coord i j r; rw [atBit] at rel
        simp only [Bool.and_true] at rel
        by_cases e : x i r=x j r
        · exact cross.2 ((rel.mp (sameAt.mp e)).mp e)
        · have sw : (x i r=x j r) ↔ (w i=w j) := iff_of_false e cross.2
          exact e (sameAt.mpr (rel.mpr sw))
      · have keep k (kl : k≤l) : (y i k=y j k) ↔ (x i k=x j k) := by
          by_cases kr : k<r; · rw [before _ _ kr,before _ _ kr]
          have h : w i=w j := by by_contra ne; exact cross ⟨by omega,ne⟩
          simp [coord,h]
        have eq:=atCut y n i j l orig.1 (fun k kl => (keep k kl.le).2 (orig.2.1 k kl))
          (by rcases eq_or_lt_of_le orig.1 with e|h; · exact Or.inl e
              exact Or.inr (fun e => orig.2.2 h ((keep l le_rfl).1 e)))
        exact iff_of_false (not_not_intro eq) cross
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨y,improve,cap⟩; let w:=fun i => x i r ^^ y i r
    have eq:= (cutoff y n a b).2.1 r improve; have ne : x a r≠x b r := tag.2.2 split
    have d : w a≠w b := by dsimp [w]; rw [eq]; simp [ne]
    refine ⟨w,d,le_trans ?_ cap⟩; apply sum_le_sum; intro j _
    let i:=s j; let k:=t j; by_cases ch : report y n i k=report x n i k
    · have notCross : ¬(r≤report x n i k ∧ w i≠w k) := by
        rintro ⟨le,notSame⟩; apply notSame
        have old:=cutoff x n i k; have new:=cutoff y n i k
        apply (togg ..).2; rcases lt_or_eq_of_le le with lt|e
        · exact iff_of_true (old.2.1 r lt) (new.2.1 r (ch ▸ lt))
        · have h:=ch.trans e.symm
          have o:=old.2.2 (e ▸ split); have v:=new.2.2 (h ▸ split)
          rw [←e] at o; rw [h] at v; exact iff_of_false o v
      change (if r≤report x n i k ∧ w i≠w k then fee j else 0)≤_
      simp [notCross]
    · change (if r≤report x n i k ∧ w i≠w k then fee j else 0)≤
          if report y n i k=report x n i k then 0 else fee j
      split_ifs <;> omega
  · rintro ⟨w,d,cap⟩; obtain ⟨y,cl,exact'⟩:=make w d
    refine ⟨y,?_,le_trans (le_of_eq ?_) cap⟩
    · rw [atCut y n a b n le_rfl cl (Or.inl rfl)]; exact split
    · apply sum_congr rfl; intro j _; have h:=exact' (s j) (t j); split_ifs <;> tauto
  · intro w d; obtain ⟨y,cl,h⟩:=make w d; exact ⟨y,cl,fun j => h (s j) (t j)⟩

end PrefixClone
