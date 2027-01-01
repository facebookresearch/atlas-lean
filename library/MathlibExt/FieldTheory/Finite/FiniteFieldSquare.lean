/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Roots

/-!
# A square avoiding `0`, `1`, and `-1` in a finite field

Source: `v1/Atlas/AlgebraNotes/code/SimpleGroups.lean`
(`exists_sq_not_in_zero_one_neg_one'`, fully proved there), formalizing the
book's Lemma in the proof that `SL₂` is simple (Proof of Theorem
(`SL₂` simple)): if `|F| > 5`, then there exists some `r ∈ F` such that
`r ^ 2` is not `0`, `1`, or `-1`.

The proof is counting: if every square landed in `{0, 1, -1}`, then every
element of `F` would lie in one of three fibres of the squaring map. The
fibre of `0` has at most one element, and every other fibre has at most two
elements (two elements with the same square are equal up to sign), so
`|F| ≤ 1 + 2 + 2 = 5`, contradicting `5 < |F|`.
-/

@[expose] public section

set_option autoImplicit false

/-- **A square avoiding $0$, $1$ and $-1$ in a finite field.** If $F$ is a finite field with
more than five elements, then there is an element $r \in F$ with $r^2 \neq 0$, $r^2 \neq 1$
and $r^2 \neq -1$. -/
theorem exists_sq_ne_zero_one_neg_one {F : Type*} [Field F] [Fintype F]
    (hF : 5 < Fintype.card F) :
    ∃ r : F, r ^ 2 ≠ 0 ∧ r ^ 2 ≠ 1 ∧ r ^ 2 ≠ -1 := by
  classical
  let roots (a : F) := (Polynomial.nthRoots 2 a).toFinset
  have hroots (a : F) : (roots a).card ≤ 2 :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 2 a)
  have hcard : (insert 0 (roots 1 ∪ roots (-1))).card < (Finset.univ : Finset F).card := by
    calc
      _ ≤ (roots 1 ∪ roots (-1)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (roots 1).card + (roots (-1)).card + 1 := Nat.succ_le_succ (Finset.card_union_le _ _)
      _ ≤ 2 + 2 + 1 := Nat.succ_le_succ (add_le_add (hroots 1) (hroots (-1)))
      _ < _ := by rwa [Finset.card_univ]
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨r, ?_⟩
  simpa only [roots, Finset.mem_insert, Finset.mem_union, Multiset.mem_toFinset,
    Polynomial.mem_nthRoots (by decide : 0 < 2), not_or, ne_eq, sq_eq_zero_iff] using hr
