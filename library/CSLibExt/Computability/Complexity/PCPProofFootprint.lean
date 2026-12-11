/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-! # The active addresses of a nonadaptive verifier -/

@[expose] public section
namespace ProofFootprint

/-- **Collect all addresses queried for at least one choice of random seed.**
For each seed the verifier supplies an ordered query list. An address shared by several
seeds, or repeated within a list, occupies only one place in the resulting finite set.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §18.1, Definition 18.1 and Note 1 after Theorem 18.2, p. 353,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the used part of a nonadaptive
proof in the note after the PCP theorem. -/
def used {S A : Type*} [Fintype S] [DecidableEq A] (ask : S → List A) : Finset A :=
  Finset.univ.biUnion (fun s => (ask s).toFinset)

private theorem inside {S A : Type*} [Fintype S] [DecidableEq A] (ask : S → List A)
    (s : S) (a : A) (h : a ∈ ask s) : a ∈ used ask :=
  Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,List.mem_toFinset.mpr h⟩

/-- **Read the compressed proof in the original per-seed order.**
An assignment on the used-address subtype is sufficient to answer the entire query list.
Repeated addresses still yield repeated answers, rather than independent choices.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §18.1, Definition 18.1 and Note 1 after Theorem 18.2, p. 353,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This gives the restriction-side
transcript in the proof compression argument. -/
@[no_expose] def answers {S A : Type*} [Fintype S] [DecidableEq A] (ask : S → List A)
    (proof : {a : A // a ∈ used ask} → Bool) (s : S) : List Bool :=
  (ask s).attach.map fun a => proof ⟨a.val,inside ask s a.val a.property⟩

/-- **Deleting unused coordinates preserves all attainable seed-by-seed verdicts.**
For any finite seed space, at most $q$ nonadaptive queries per seed and any final test,
there are at most $q|S|$ active addresses. For every Boolean verdict pattern on the seeds,
a full proof realizes that pattern exactly when an active-coordinate proof does. Thus the
same bound specializes to $q2^r$ for $r$ random bits, with no condition on the final test.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §18.1, Definition 18.1 and Note 1 after Theorem 18.2, p. 353,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The note gives the length bound; exact
preservation in both directions is proved here. -/
theorem compression {S A : Type*} [Fintype S] [DecidableEq A] (ask : S → List A)
    (test : S → List Bool → Bool) (q : Nat) (width : ∀ s, (ask s).length ≤ q) :
    (used ask).card ≤ Fintype.card S*q ∧ ∀ target : S → Bool,
      (∃ p : A → Bool, ∀ s, test s ((ask s).map p) = target s) ↔
      ∃ p : {a : A // a ∈ used ask} → Bool, ∀ s, test s (answers ask p s) = target s := by
  constructor
  · calc (used ask).card ≤ ∑ s, (ask s).toFinset.card := Finset.card_biUnion_le
         _ ≤ ∑ _ : S, q := Finset.sum_le_sum fun s _ => (List.toFinset_card_le _).trans (width s)
         _ = _ := by simp
  · intro target; constructor
    · rintro ⟨p,ok⟩; refine ⟨fun a => p a.val,?_⟩; intro s; simpa [answers] using ok s
    · rintro ⟨p,ok⟩
      let full := fun a => if h : a ∈ used ask then p ⟨a,h⟩ else false
      refine ⟨full,?_⟩; intro s; rw [←ok s]; congr 1
      change (ask s).map full = (ask s).attach.map _
      calc (ask s).map full = (ask s).attach.map (fun a => full a.val) := by simp
           _ = _ := by
             apply List.map_congr_left; intro x _; simp [full,inside ask s x.val x.property]

end ProofFootprint
