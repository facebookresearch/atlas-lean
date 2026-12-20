/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LogicProgramming.SemiNaive

/-!
# Tests for semi-naive evaluation of ground definite programs

Semi-naive evaluation of `p ← q`, `q ←`, which finds `q`, then `p`, then nothing, and stops at the
least model `{p, q}`; a round from a set that does not contain the naive consequences of its old
part, where the semi-naive round misses a new consequence; and the infinite program `0 ←`,
`n + 2 ← n` over `ℕ`, whose semi-naive evaluation never stops.
-/

namespace CSLibExtTest.Languages.LogicProgramming.SemiNaive

open Cslib.LogicProgramming

/-- Three propositional atoms. -/
private inductive Atom
  | p
  | q
  | r

open Atom

/-- The two-clause program `p ← q`, `q ←`. -/
private def twoClause : Set (DefiniteClause Atom) :=
  {⟨p, [q]⟩, ⟨q, []⟩}

/-- Before the first round, the current set is empty and the new atoms are the fact `q`. -/
example : seminaive twoClause 0 = (∅, {q}) := by
  simp only [seminaive, Prod.mk.injEq, true_and]
  ext a
  cases a <;> simp [twoClause, immediateConsequence]

/-- After one round, the current set is `{q}` and the new atoms are `{p}`. -/
example : seminaive twoClause 1 = ({q}, {p}) := by
  rw [seminaive_eq, Prod.mk.injEq]
  constructor <;> ext a <;> cases a <;> simp [twoClause, immediateConsequence]

/-- After two rounds, no new atoms are found. -/
private theorem seminaive_twoClause_two_snd : (seminaive twoClause 2).2 = ∅ := by
  rw [seminaive_eq]
  ext a
  cases a <;> simp [twoClause, immediateConsequence]

/-- Semi-naive evaluation of `p ← q`, `q ←` stops after two rounds at the least model `{p, q}`. -/
example : leastModel twoClause = {p, q} := by
  rw [← seminaive_fst_eq_leastModel_of_snd_eq_empty seminaive_twoClause_two_snd, seminaive_eq]
  ext a
  cases a <;> simp [twoClause, immediateConsequence]

/-- The program `p ← q`, `r ← p`. -/
private def chain : Set (DefiniteClause Atom) :=
  {⟨p, [q]⟩, ⟨r, [p]⟩}

/-- The hypothesis `T_P(S') ⊆ S` of `seminaiveDelta_diff_eq` is needed: for `p ← q`, `r ← p` and
`S = S' = {q}`, the round from `S` and `S \ S' = ∅` finds nothing, although
`p ∈ T_P({q}) \ {q}`. -/
example : seminaiveDelta chain {q} ({q} \ {q}) = ∅ ∧
    p ∈ immediateConsequence chain {q} \ {q} := by
  constructor
  · ext a
    simp [seminaiveDelta]
  · simp [chain, immediateConsequence]

/-- The infinite program `0 ←` and `n + 2 ← n` for every `n : ℕ`. -/
private def evens : Set (DefiniteClause ℕ) :=
  {c | c = ⟨0, []⟩ ∨ ∃ n, c = ⟨n + 2, [n]⟩}

/-- One application of `T_P` for `0 ←`, `n + 2 ← n`. -/
private theorem mem_immediateConsequence_evens {I : Set ℕ} {a : ℕ} :
    a ∈ immediateConsequence evens I ↔ a = 0 ∨ ∃ k ∈ I, a = k + 2 := by
  constructor
  · rintro ⟨c, (rfl | ⟨k, rfl⟩), rfl, hb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨k, hb k (by simp), rfl⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨⟨0, []⟩, Or.inl rfl, rfl, by simp⟩
    · exact ⟨⟨k + 2, [k]⟩, Or.inr ⟨k, rfl⟩, rfl, by simpa using hk⟩

/-- The `n`-th naive iterate for `0 ←`, `n + 2 ← n` is the set of even numbers below `2 n`. -/
private theorem iterate_evens (n : ℕ) :
    (immediateConsequence evens)^[n] ∅ = {m | m % 2 = 0 ∧ m < 2 * n} := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext a
    rw [Function.iterate_succ_apply', mem_immediateConsequence_evens, ih]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨k, ⟨hk, hk'⟩, rfl⟩) <;> omega
    · intro ⟨ha, ha'⟩
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr ⟨a - 2, ⟨by omega, by omega⟩, by omega⟩

/-- Semi-naive evaluation of `0 ←`, `n + 2 ← n` finds exactly the new atom `2 n` in round `n + 1`,
so it never stops. -/
example (n : ℕ) : (seminaive evens n).2 = {2 * n} := by
  rw [seminaive_eq, iterate_evens, iterate_evens]
  ext m
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  omega

end CSLibExtTest.Languages.LogicProgramming.SemiNaive
