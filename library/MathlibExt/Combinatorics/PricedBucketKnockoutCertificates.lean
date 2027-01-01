/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Bucket deletion certificates for injective dictionaries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1.1, matching and distinct choices, pp. 15–16; §3.5.3, dictionary addresses, pp. 66–67. Vadhan
discusses matchings and collision-free dictionary placement. Keys with address menus, priced
deletions and the sharp robustness test are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PricedBucketKnockoutCertificates
open Finset
variable {I B : Type*} [DecidableEq B]

/-- **Placement surviving a set of bucket failures.** Each key must choose one live
address from its own menu, and distinct keys must receive different addresses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1.1, matching and distinct choices, pp. 15–16; §3.5.3, dictionary addresses, pp. 66–67. Vadhan
uses matchings and distinct dictionary addresses. Here the menu may vary by key and some buckets
have failed. -/
def survives (M : I → Finset B) (D : Finset B) :=
  ∃ f : I → B, Function.Injective f ∧ ∀ i, f i ∈ M i \ D

/-- **Sharp priced knockout test.** With nonnegative integer prices, a budget can
disable every placement if and only if it can buy a set of neighbors of some nonempty key
group whose size is exactly the group's surplus plus one, truncated to zero if it was
already deficient. With unit prices every failure set of size at most $b$ can be tolerated
exactly when each nonempty group has at least $b$ more neighbors than keys. Empty key
sets require no separate feasibility hypothesis.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1.1, matching and distinct choices, pp. 15–16; §3.5.3, dictionary addresses, pp. 66–67. Vadhan
uses perfect matchings and collision-free address assignments. The priced neighbor certificate
and the uniform resilience margin are proved here. -/
theorem knockout (M : I → Finset B) (price : B → ℕ) (b : ℕ) :
    let N := fun S : Finset I ↦ S.biUnion M; let cost := fun D : Finset B ↦ ∑ j ∈ D,price j
    ((∃ D,cost D≤b ∧ ¬survives M D) ↔ ∃ S : Finset I,S.Nonempty ∧
        ∃ T ⊆ N S,T.card=(N S).card+1-S.card ∧ cost T≤b) ∧
      ((∀ D : Finset B,D.card≤b → survives M D) ↔
        ∀ S : Finset I,S.Nonempty → S.card+b≤(N S).card) := by
  classical
  intro N cost
  have hall D : survives M D ↔ ∀ S : Finset I,S.card≤(N S \ D).card := by
    unfold survives; rw [← all_card_le_biUnion_card_iff_exists_injective]; apply forall_congr'
    intro S; have eq : S.biUnion (fun i ↦ M i \ D)=N S \ D := by ext j; simp [N]; aesop
    rw [eq]
  have cut D (bad : ¬survives M D) : ∃ S : Finset I,S.Nonempty ∧
      ∃ T ⊆ N S,T ⊆ D ∧ T.card=(N S).card+1-S.card := by
    rw [hall] at bad; push Not at bad; obtain ⟨S,lt⟩ := bad
    have count := card_sdiff_add_card_inter (N S) D
    have pos : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨T,sub,eq⟩ := exists_subset_card_eq (show (N S).card+1-S.card≤((N S) ∩ D).card by omega)
    exact ⟨S,pos,T,sub.trans inter_subset_left,sub.trans inter_subset_right,eq⟩
  have fail (S : Finset I) (pos : S.Nonempty) (T : Finset B) (sub : T ⊆ N S)
      (eq : T.card=(N S).card+1-S.card) : ¬survives M T := by
    intro h; have le := (hall T).mp h S; rw [card_sdiff_of_subset sub] at le
    have n := card_pos.mpr pos; omega
  constructor
  · constructor
    · rintro ⟨D,under,bad⟩; obtain ⟨S,pos,T,sub,inside,eq⟩ := cut D bad
      exact ⟨S,pos,T,sub,eq,
        (sum_le_sum_of_subset_of_nonneg inside (fun _ _ _ ↦ Nat.zero_le _)).trans under⟩
    · rintro ⟨S,pos,T,sub,eq,under⟩; exact ⟨T,under,fail S pos T sub eq⟩
  · constructor
    · intro robust S pos; by_contra! small
      have sc := card_pos.mpr pos
      obtain ⟨T,sub,eq⟩ := exists_subset_card_eq (show (N S).card+1-S.card≤(N S).card by omega)
      exact fail S pos T sub eq (robust T (by omega))
    · intro margin D under; by_contra bad; obtain ⟨S,pos,T,_,inside,eq⟩ := cut D bad
      have bound := margin S pos; have le := (card_le_card inside).trans under; omega

end MathlibExt.Combinatorics.PricedBucketKnockoutCertificates
