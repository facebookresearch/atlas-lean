/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.DA.EncodedDFA
public import Mathlib.Data.Set.SymmDiff
import Mathlib.Logic.Function.Basic

/-!
# Minimally adequate teachers for regular languages

The learner can ask membership and equivalence queries over a fixed finite alphabet.
An equivalence reply is either an affirmation or a distinguishing word. Choosing a teacher
for a given regular language here is an existence result about the oracle.
-/

@[expose] public section

open scoped symmDiff

namespace Cslib.Automata

variable {α : Type*}

/-- The legal equivalence replies for target language `U` and proposal `V`. The affirmative
reply `none` requires equality. A reply `some w` is legal precisely when `w` belongs to
exactly one of the two languages.

Source: [D. Angluin, *Learning regular sets from queries and counterexamples* (§§1.1–1.2,
pp. 88–89, and the opening of §2, pp. 89–90)][angluin1987learning] (not read; unverified). -/
def IsEquivalenceReply (U V : Language α) : Option (List α) → Prop
  | none => V = U
  | some w => w ∈ U ∆ V

/-- A minimally adequate teacher for an unknown regular language `U` over a known finite
alphabet `α`. On each finite word the teacher answers yes exactly for membership in `U`.
For each regular language proposed over `α`, the teacher answers yes (`none`) if it equals
`U` and otherwise returns any word belonging to exactly one of the two languages. The
alphabet is finite as part of the query model even though the answer conditions do not
enumerate its letters.

Source: [D. Angluin, *Learning regular sets from queries and counterexamples* (§§1.1–1.2,
pp. 88–89, and the opening of §2, pp. 89–90)][angluin1987learning] (not read; unverified). -/
structure MinimallyAdequateTeacher [Finite α] (U : {L : Language α // L.IsRegular}) where
  /-- The Boolean membership answer for each word. -/
  membership : List α → Bool
  /-- The response to each regular-language proposal. -/
  equivalence : {L : Language α // L.IsRegular} → Option (List α)
  /-- A word receives a positive answer exactly when it belongs to the target. -/
  membership_spec : ∀ w, membership w = true ↔ w ∈ U.val
  /-- Each equivalence reply is legal for the target and the proposed language. -/
  equivalence_spec : ∀ V, IsEquivalenceReply U.val V.val (equivalence V)

namespace MinimallyAdequateTeacher

variable [Finite α] {U : {L : Language α // L.IsRegular}}

/-- Every regular language over a finite alphabet admits a minimally adequate teacher.
The existence statement gives no computability or query bound. -/
theorem nonempty (U : {L : Language α // L.IsRegular}) :
    Nonempty (MinimallyAdequateTeacher U) := by
  classical
  have answer (V : {L : Language α // L.IsRegular}) :
      ∃ r, IsEquivalenceReply U.val V.val r := by
    by_cases h : V.val = U.val
    · exact ⟨none, h⟩
    obtain ⟨w, hw⟩ := Set.symmDiff_nonempty.mpr (Ne.symm h)
    exact ⟨some w, hw⟩
  choose f hf using answer
  exact ⟨⟨fun w => decide (w ∈ U.val), f, by simp, hf⟩⟩

/-- A proposed reply to a regular-language query is realized by some minimally adequate
teacher for the regular target exactly when it is a legal reply. In particular, every
distinguishing word is possible, regardless of length. -/
theorem exists_equivalence_eq_iff (U V : {L : Language α // L.IsRegular})
    (r : Option (List α)) :
    (∃ T : MinimallyAdequateTeacher U, T.equivalence V = r) ↔
      IsEquivalenceReply U.val V.val r := by
  classical
  constructor
  · rintro ⟨T, rfl⟩
    exact T.equivalence_spec V
  · intro hr
    obtain ⟨T⟩ := nonempty U
    refine ⟨⟨T.membership, Function.update T.equivalence V r, T.membership_spec, ?_⟩,
      Function.update_self _ _ _⟩
    intro W
    by_cases h : W = V
    · subst W
      rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact T.equivalence_spec W

variable (T : MinimallyAdequateTeacher U)

/-- For a minimally adequate teacher, the affirmative answer `none` occurs exactly when
the regular proposal denotes the target language. -/
theorem equivalence_eq_none_iff (V : {L : Language α // L.IsRegular}) :
    T.equivalence V = none ↔ V.val = U.val := by
  have h := T.equivalence_spec V
  cases e : T.equivalence V with
  | none =>
    rw [e] at h
    exact iff_of_true rfl h
  | some w =>
    rw [e] at h
    have hne : V.val ≠ U.val := Ne.symm (Set.symmDiff_nonempty.mp ⟨w, h⟩)
    simp [hne]

variable {Q : Type*} [Finite Q]

/-- The equivalence query presented by a deterministic automaton with finitely many
states asks about its accepted language over the teacher's alphabet.

Source: [D. Angluin, *Learning regular sets from queries and counterexamples* (§§1.1–1.2,
pp. 88–89, and the opening of §2, pp. 89–90)][angluin1987learning] (not read; unverified). -/
def queryDFA (M : DFA α Q) : Option (List α) :=
  T.equivalence ⟨M.accepts, Language.isRegular_iff.mpr ⟨Q, Fintype.ofFinite Q, M, rfl⟩⟩

/-- Over a finite alphabet with decidable equality, every finite-state DFA admits an
`EncodedDFA` with the same language and the same equivalence reply from the teacher.
This extends `EncodedDFA.exists_language_eq` to the teacher's response. -/
theorem exists_encoded_query [DecidableEq α] (M : DFA α Q) :
    ∃ D : EncodedDFA α, ∃ hD : D.language.IsRegular, D.language = M.accepts ∧
      T.equivalence ⟨D.language, hD⟩ = T.queryDFA M := by
  obtain ⟨D, h⟩ := EncodedDFA.exists_language_eq M
  have hD : D.language.IsRegular :=
    Language.isRegular_iff.mpr ⟨Q, Fintype.ofFinite Q, M, h.symm⟩
  refine ⟨D, hD, h, ?_⟩
  unfold queryDFA
  exact congrArg T.equivalence (Subtype.ext h)

end MinimallyAdequateTeacher
end Cslib.Automata
