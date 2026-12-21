/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LogicProgramming.NormalProgram.Basic

/-!
# Tests for finite ground normal programs, finite layer

Lifschitz's program (9) with its two minimal models (5) and (6); the one-rule programs
`p ← not q`, `q ← not p`, `p ← not p` and `p ← q, not q`; the definite program `p. q ← p.`; empty
programs over an empty and a nonempty atom type; a fact; repeated and reordered body lists; an
atom that does not occur in the program; and applications of the monotonicity, antitonicity,
definiteness and relevant-atom theorems.
-/

namespace CSLibExtTest.Languages.LogicProgramming.NormalProgram.Basic

open Cslib.LogicProgramming Cslib.LogicProgramming.NormalProgram

/-! ## Lifschitz's program (9) -/

/-- The ground atoms `p(a), p(b), q(a), q(b), r(a), r(b)` of program (9). -/
private inductive A9
  | pa
  | pb
  | qa
  | qb
  | ra
  | rb
  deriving DecidableEq

open A9

/-- Program (9): `p(a). p(b). q(a). r(a) ← p(a), not q(a). r(b) ← p(b), not q(b).` -/
private def prog9 : NormalProgram A9 :=
  {.ofLists pa [] [], .ofLists pb [] [], .ofLists qa [] [], .ofLists ra [pa] [qa],
    .ofLists rb [pb] [qb]}

/-- The minimal model (5), `{p(a), p(b), q(a), r(b)}`. -/
private def m5 : Finset A9 := {pa, pb, qa, rb}

/-- The minimal model (6), `{p(a), p(b), q(a), q(b)}`. -/
private def m6 : Finset A9 := {pa, pb, qa, qb}

theorem t01_isFinModel_m5 : prog9.IsFinModel m5 := by
  decide

theorem t01_isFinModel_m6 : prog9.IsFinModel m6 := by
  decide

theorem t01_finImmediateConsequence_m5 : prog9.finImmediateConsequence m5 = m5 := by
  decide

theorem t01_finImmediateConsequence_m6 : prog9.finImmediateConsequence m6 = {pa, pb, qa} := by
  decide

theorem t01_finImmediateConsequence_m6_ne : prog9.finImmediateConsequence m6 ≠ m6 := by
  decide

theorem t01_not_isFinModel_empty : ¬prog9.IsFinModel ∅ := by
  decide

theorem t01_not_isDefinite : ¬prog9.IsDefinite := by
  decide

/-! ## Three atoms -/

/-- Three propositional atoms. -/
private inductive Atom
  | p
  | q
  | r
  deriving DecidableEq

open Atom

/-- The one-rule program `p ← not q`. -/
private def negOne : NormalProgram Atom := {.ofLists p [] [q]}

theorem t02_finImmediateConsequence_empty : negOne.finImmediateConsequence ∅ = {p} := by
  decide

theorem t02_finImmediateConsequence_q : negOne.finImmediateConsequence {q} = ∅ := by
  decide

theorem t02_not_monotone : ¬Monotone negOne.finImmediateConsequence := by
  intro h
  have hle : negOne.finImmediateConsequence ∅ ⊆ negOne.finImmediateConsequence {q} :=
    h (Finset.empty_subset _)
  rw [t02_finImmediateConsequence_empty, t02_finImmediateConsequence_q] at hle
  simp at hle

/-- Two propositional atoms. -/
private inductive Two
  | p
  | q
  deriving DecidableEq

/-- The one-rule program `p ← not q` over two atoms. -/
private def pNotQ : NormalProgram Two := {.ofLists Two.p [] [Two.q]}

/-- The one-rule program `q ← not p` over two atoms. -/
private def qNotP : NormalProgram Two := {.ofLists Two.q [] [Two.p]}

theorem t03_same_models : ∀ I : Finset Two, pNotQ.IsFinModel I ↔ qNotP.IsFinModel I := by
  intro I
  simp [pNotQ, qNotP, NormalProgram.IsFinModel, GroundRule.FinSatisfies,
    GroundRule.FinBodyHolds]
  by_cases hp : Two.p ∈ I <;> by_cases hq : Two.q ∈ I <;> simp_all

theorem t03_finImmediateConsequence_empty_ne :
    pNotQ.finImmediateConsequence ∅ ≠ qNotP.finImmediateConsequence ∅ := by
  decide

/-- The definite program `p. q ← p.` -/
private def defProg : NormalProgram Atom := {.ofLists p [] [], .ofLists q [p] []}

theorem t04_isDefinite : defProg.IsDefinite := by
  decide

theorem t04_finImmediateConsequence_empty : defProg.finImmediateConsequence ∅ = {p} := by
  decide

theorem t04_finImmediateConsequence_p : defProg.finImmediateConsequence {p} = {p, q} := by
  decide

theorem t04_monotone : Monotone defProg.finImmediateConsequence := by
  exact monotone_finImmediateConsequence_of_isDefinite t04_isDefinite

/-! ## Empty programs -/

theorem t05_isFinModel_empty : (∅ : NormalProgram Empty).IsFinModel ∅ := by
  decide

theorem t05_finImmediateConsequence_empty :
    (∅ : NormalProgram Empty).finImmediateConsequence ∅ = ∅ := by
  decide

theorem t06_isFinModel : ∀ I : Finset ℕ, (∅ : NormalProgram ℕ).IsFinModel I := by
  intro I
  simp [NormalProgram.IsFinModel]

theorem t06_finImmediateConsequence : ∀ I : Finset ℕ,
    (∅ : NormalProgram ℕ).finImmediateConsequence I = ∅ := by
  intro I
  simp [NormalProgram.finImmediateConsequence]

/-! ## A fact, repeated body atoms and an inconsistent body -/

/-- The fact `p.` -/
private def factP : NormalProgram Atom := {.ofLists p [] []}

theorem t07_finImmediateConsequence : ∀ I : Finset Atom,
    factP.finImmediateConsequence I = {p} := by
  intro I
  have hmem : ∀ r ∈ factP, r.FinBodyHolds I := by
    intro r hr
    simp only [factP, Finset.mem_singleton] at hr
    subst hr
    refine ⟨?_, ?_⟩
    · intro a ha
      simp at ha
    · intro a ha
      simp at ha
  rw [NormalProgram.finImmediateConsequence, Finset.filter_true_of_mem hmem]
  simp [factP]

theorem t07_isFinModel_iff : ∀ I : Finset Atom, factP.IsFinModel I ↔ p ∈ I := by
  intro I
  have hmem : ∀ r ∈ factP, r.FinBodyHolds I := by
    intro r hr
    simp only [factP, Finset.mem_singleton] at hr
    subst hr
    refine ⟨?_, ?_⟩
    · intro a ha
      simp at ha
    · intro a ha
      simp at ha
  constructor
  · intro h
    have hr : GroundRule.ofLists p [] [] ∈ factP := by simp [factP]
    exact h _ hr (hmem _ hr)
  · intro h r hr hs
    simp only [factP, Finset.mem_singleton] at hr
    subst hr
    simpa using h

theorem t08_head :
    (GroundRule.ofLists p [q, r, q] [r, r]).head = (GroundRule.ofLists p [r, q] [r]).head := by
  rfl

theorem t08_pos :
    (GroundRule.ofLists p [q, r, q] [r, r]).pos = (GroundRule.ofLists p [r, q] [r]).pos := by
  decide

theorem t08_neg :
    (GroundRule.ofLists p [q, r, q] [r, r]).neg = (GroundRule.ofLists p [r, q] [r]).neg := by
  decide

theorem t09_not_finBodyHolds : ∀ I : Finset Atom,
    ¬(GroundRule.ofLists p [q] [q]).FinBodyHolds I := by
  intro I h
  have hq : q ∈ (GroundRule.ofLists p [q] [q]).pos := by simp
  have hq' : q ∈ (GroundRule.ofLists p [q] [q]).neg := by simp
  exact h.2 q hq' (h.1 q hq)

theorem t09_finSatisfies : ∀ I : Finset Atom, (GroundRule.ofLists p [q] [q]).FinSatisfies I := by
  intro I h
  exact absurd h (t09_not_finBodyHolds I)

theorem t09_finImmediateConsequence : ∀ I : Finset Atom,
    ({GroundRule.ofLists p [q] [q]} : NormalProgram Atom).finImmediateConsequence I = ∅ := by
  intro I
  have hmem : ∀ r ∈ ({GroundRule.ofLists p [q] [q]} : NormalProgram Atom),
      ¬r.FinBodyHolds I := by
    intro r hr
    simp only [Finset.mem_singleton] at hr
    subst hr
    exact t09_not_finBodyHolds I
  rw [NormalProgram.finImmediateConsequence, Finset.filter_false_of_mem hmem,
    Finset.image_empty]

/-! ## An atom that does not occur in the program -/

theorem t10_isFinModel_insert : ∀ I : Finset Atom,
    negOne.IsFinModel (insert r I) ↔ negOne.IsFinModel I := by
  intro I
  have hrule : ∀ J : Finset Atom, negOne.IsFinModel J ↔
      (GroundRule.ofLists p [] [q]).FinSatisfies J := by
    intro J
    constructor
    · intro h
      exact h _ (by simp [negOne])
    · intro h s hs body
      simp only [negOne, Finset.mem_singleton] at hs
      subst hs
      exact h body
  rw [hrule, hrule]
  simp only [GroundRule.FinSatisfies, GroundRule.FinBodyHolds,
    GroundRule.ofLists_pos, GroundRule.ofLists_neg, GroundRule.ofLists_head]
  simp

theorem t10_finImmediateConsequence_insert : ∀ I : Finset Atom,
    negOne.finImmediateConsequence (insert r I) = negOne.finImmediateConsequence I := by
  intro I
  have hbody : ∀ s ∈ negOne, s.FinBodyHolds (insert r I) ↔ s.FinBodyHolds I := by
    intro s hs
    simp only [negOne, Finset.mem_singleton] at hs
    subst hs
    simp only [GroundRule.FinBodyHolds, GroundRule.ofLists_pos,
      GroundRule.ofLists_neg]
    simp
  ext a
  simp only [mem_finImmediateConsequence]
  constructor
  · rintro ⟨s, hs, hb, ha⟩
    exact ⟨s, hs, (hbody s hs).mp hb, ha⟩
  · rintro ⟨s, hs, hb, ha⟩
    exact ⟨s, hs, (hbody s hs).mpr hb, ha⟩

/-! ## `p ← not p` -/

/-- The one-rule program `p ← not p`. -/
private def selfNeg : NormalProgram Atom := {.ofLists p [] [p]}

theorem t11_isFinModel_p : selfNeg.IsFinModel {p} := by
  decide

theorem t11_not_isFinModel_empty : ¬selfNeg.IsFinModel ∅ := by
  decide

theorem t11_finImmediateConsequence_empty : selfNeg.finImmediateConsequence ∅ = {p} := by
  decide

theorem t11_finImmediateConsequence_p : selfNeg.finImmediateConsequence {p} = ∅ := by
  decide

theorem t11_no_fixed_point : ∀ I : Finset Atom, selfNeg.finImmediateConsequence I ≠ I := by
  intro I
  by_cases h : p ∈ I
  · have hc : selfNeg.finImmediateConsequence I = ∅ := by
      have hmem : ∀ r ∈ selfNeg, ¬r.FinBodyHolds I := by
        intro r hr
        simp only [selfNeg, Finset.mem_singleton] at hr
        subst hr
        intro hb
        exact hb.2 p (by simp) h
      rw [NormalProgram.finImmediateConsequence, Finset.filter_false_of_mem hmem,
        Finset.image_empty]
    rw [hc]
    intro he
    rw [← he] at h
    exact Finset.notMem_empty p h
  · have hc : selfNeg.finImmediateConsequence I = {p} := by
      have hmem : ∀ r ∈ selfNeg, r.FinBodyHolds I := by
        intro r hr
        simp only [selfNeg, Finset.mem_singleton] at hr
        subst hr
        refine ⟨?_, ?_⟩
        · intro a ha
          simp at ha
        · intro a ha
          simp only [GroundRule.ofLists_neg, List.mem_toFinset,
            List.mem_singleton] at ha
          subst ha
          exact h
      rw [NormalProgram.finImmediateConsequence, Finset.filter_true_of_mem hmem]
      simp [selfNeg]
    rw [hc]
    intro he
    apply h
    rw [← he]
    exact Finset.mem_singleton_self p

/-! ## Applications of the general theorems -/

theorem t12_prefixed_point : prog9.finImmediateConsequence m5 ⊆ m5 := by
  exact isFinModel_iff_finImmediateConsequence_subset.mp t01_isFinModel_m5

theorem t12_split_mono_left :
    negOne.finSplitConsequence ∅ ∅ ⊆ negOne.finSplitConsequence {q} ∅ := by
  exact finSplitConsequence_mono_left negOne ∅ (Finset.empty_subset _)

theorem t12_split_anti_right :
    negOne.finSplitConsequence ∅ {q} ⊆ negOne.finSplitConsequence ∅ ∅ := by
  exact finSplitConsequence_anti_right negOne ∅ (Finset.empty_subset _)

theorem t12_split_strict :
    negOne.finSplitConsequence ∅ {q} = ∅ ∧ negOne.finSplitConsequence ∅ ∅ = {p} := by
  decide

theorem t12_split_definite :
    defProg.finSplitConsequence {p} ∅ = defProg.finSplitConsequence {p} {p, q} := by
  exact finSplitConsequence_eq_of_isDefinite t04_isDefinite _ _ _

theorem t12_not_forall_monotone :
    ¬∀ P : NormalProgram Atom, Monotone P.finImmediateConsequence := by
  exact @not_forall_monotone_finImmediateConsequence Atom _ ⟨p⟩

theorem t12_atoms : negOne.atoms = {p, q} := by
  decide

theorem t12_isFinModel_inter_atoms :
    negOne.IsFinModel ({r} ∩ negOne.atoms) ↔ negOne.IsFinModel {r} := by
  exact isFinModel_inter_atoms_iff negOne {r}

theorem t12_finImmediateConsequence_inter_atoms :
    negOne.finImmediateConsequence ({q, r} ∩ negOne.atoms) =
      negOne.finImmediateConsequence {q, r} := by
  exact finImmediateConsequence_inter_atoms negOne {q, r}

end CSLibExtTest.Languages.LogicProgramming.NormalProgram.Basic
