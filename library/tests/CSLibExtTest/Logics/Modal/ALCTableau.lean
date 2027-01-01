/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ALCTableau

/-!
# Tests for the ALC tableau algorithm

Covers `normalize` work counts and NNF output (including the tight `8 * conceptSize` bound on
`.false`), degenerate branch sets (`∅`, `{[]}`, empty role type `PEmpty`, higher domain universe),
all four expansion rules (`conj`, `disj`, `existsRole`, `forallRole`), clash detection on
unsatisfiable concepts (`p ⊓ ¬p` and `∃r.p ⊓ ∀r.¬p`), satisfiability via complete open branches
(`(p ⊓ ¬p) ⊔ p`), an ABox with a cyclic role assertion `r(0, 0)`, unexpanded `Accepts` on
`[(p ⊓ ¬p)(0)]`, direct non-refiring of `existsRole` once a matching successor and filler are
present, and direct branch-set `Step` replacement when replacement children already belong to the
branch set.
-/

open Cslib.Logic Cslib.Logic.Modal Cslib.Logic.Modal.ALC Cslib.Logic.Modal.ALC.TableauWanted
open HasDynamicDiamond HasDynamicBox

namespace ALCTableauTest

private abbrev CUnit := Concept Unit Unit

-- Normalization: `.false` hits the exact bound `8 * conceptSize .false = 8`.
example : (normalize (Role := Unit) () true (.false : CUnit)).2 = 8 * conceptSize (.false : CUnit) :=
  rfl

example : (normalize (Role := Unit) () false (.false : CUnit)).2 = 5 := rfl

example : IsNNF Unit Unit (normalize (Role := Unit) () true (.not (dynDiamond () (.atom ())))).1 :=
  ((tableau_correct.{0, 0, 0} Unit Unit ()).1 _).1

example : (normalize (Role := Unit) () true (.not (dynDiamond () (.atom ())))).2 ≤
    8 * conceptSize (.not (dynDiamond () (.atom ())) : CUnit) :=
  ((tableau_correct.{0, 0, 0} Unit Unit ()).1 _).2.2

-- Freshness boundary checks on concept assertions and role endpoints.
example : Fresh (ConceptName := Unit) (Role := Unit) 1 [.concept (.atom ()) 0] := by
  intro α hα
  simp only [List.mem_singleton] at hα
  subst hα
  decide

example : ¬ Fresh (ConceptName := Unit) (Role := Unit) 0 [.role () 1 0] := by
  intro h
  exact (h (.role () 1 0) (by simp)).2 rfl

-- Degenerate case 1: empty branch set `∅` is terminal, non-accepting and inconsistent.
example : NNFBranches (∅ : Branches Unit Unit) := by
  intro A hA
  cases hA

example : Terminal (∅ : Branches Unit Unit) := by
  intro A hA
  cases hA

example : ¬ CollectionConsistent.{0, 0, 0} (∅ : Branches Unit Unit) := by
  have h := ((tableau_correct.{0, 0, 0} Unit Unit ()).2.1 ∅ (fun _ h => by cases h)).2.2
    ∅ Relation.ReflTransGen.refl
  have hAcc : ¬ Accepts (∅ : Branches Unit Unit) := by
    rintro ⟨A, hA, _⟩
    cases hA
  exact mt (h.2.2 (fun _ h => by cases h)).mpr hAcc

-- Degenerate case 2: singleton empty ABox `{[]}` is terminal, open and consistent (in universe 1).
example : CollectionConsistent.{0, 0, 1} ({[]} : Branches Unit PEmpty) := by
  have hNNF : NNFBranches ({[]} : Branches Unit PEmpty) := by
    intro A hA C x hCx
    simp only [Finset.mem_singleton] at hA
    subst hA
    cases hCx
  have hTerm : Terminal ({[]} : Branches Unit PEmpty) := by
    intro A hA
    simp only [Finset.mem_singleton] at hA
    subst hA
    rintro ⟨Bs, hExp⟩
    cases hExp with
    | conj h _ => cases h
    | disj h _ _ => cases h
    | existsRole h _ _ => cases h
    | forallRole h _ _ => cases h
  have hOpen : Accepts ({[]} : Branches Unit PEmpty) := by
    refine ⟨[], by simp, ?_⟩
    rintro ⟨_, _, h, _⟩
    cases h
  have h := ((tableau_correct.{0, 0, 1} Unit PEmpty ()).2.1 {[]} hNNF).2.2
    {[]} Relation.ReflTransGen.refl
  exact (h.2.2 hTerm).mp hOpen

-- Unsatisfiable concept `p ⊓ ¬p`: one `conj` step reaches a closed terminal branch set.
private abbrev clashConcept : CUnit := (Proposition.atom ()).and (.not (.atom ()))

private theorem isNNF_clashConcept : IsNNF Unit Unit clashConcept :=
  .conj (.atom ()) (.negAtom ())

example : ¬ ConceptSatisfiable.{0, 0, 0} ([] : TBox Unit Unit) clashConcept := by
  classical
  let A₀ : ABox Unit Unit ℕ := [.concept clashConcept 0]
  let A₁ : ABox Unit Unit ℕ := [.concept (.atom ()) 0, .concept (.not (.atom ())) 0] ++ A₀
  have hExp : Expansion Unit Unit A₀ [A₁] :=
    Expansion.conj (by simp [A₀]) (by simp [A₀, clashConcept, Proposition.and])
  have hStep : Step (initialConcept clashConcept 0) {A₁} := by
    refine ⟨A₀, by simp [initialConcept, A₀], [A₁], hExp, ?_⟩
    ext B
    simp [initialConcept, A₀]
  have hTerm : Terminal ({A₁} : Branches Unit Unit) := by
    intro A hA
    simp only [Finset.mem_singleton] at hA
    subst hA
    rintro ⟨Bs, hE⟩
    cases hE with
    | conj h missing =>
      simp only [A₁, A₀, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, Assertion.concept.injEq] at h
      rcases h with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, rfl⟩
      · cases hEq
      · cases hEq
      · injection hEq with h1
        injection h1 with hC hD
        injection hC with hC'
        injection hD with hD'
        subst hC'; subst hD'
        exact missing ⟨by simp [A₁], by simp [A₁]⟩
    | disj h _ _ =>
      simp only [A₁, A₀, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, Assertion.concept.injEq] at h
      rcases h with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ <;> cases hEq
    | existsRole h _ _ =>
      simp only [A₁, A₀, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, Assertion.concept.injEq] at h
      rcases h with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ <;> cases hEq
    | forallRole _ hEdge _ =>
      simp [A₁, A₀] at hEdge
  have hNotAcc : ¬ Accepts ({A₁} : Branches Unit Unit) := by
    rintro ⟨A, hA, hOpen⟩
    simp only [Finset.mem_singleton] at hA
    subst hA
    exact hOpen ⟨(), 0, by simp [A₁], by simp [A₁]⟩
  have hInit := (tableau_correct.{0, 0, 0} Unit Unit ()).2.2 clashConcept 0 isNNF_clashConcept
  have hMain := ((tableau_correct.{0, 0, 0} Unit Unit ()).2.1 _ hInit.1).2.2
    {A₁} (Relation.ReflTransGen.single hStep)
  exact mt hInit.2.mpr (mt (hMain.2.2 hTerm).mpr hNotAcc)

-- Satisfiable branching concept `(p ⊓ ¬p) ⊔ p`: `disj` reaches a set with an open branch.
private abbrev disjConcept : CUnit := clashConcept.or (.atom ())

example : ConceptSatisfiable.{0, 0, 0} ([] : TBox Unit Unit) disjConcept := by
  classical
  have hNNF : IsNNF Unit Unit disjConcept := .disj isNNF_clashConcept (.atom ())
  let A₀ : ABox Unit Unit ℕ := [.concept disjConcept 0]
  let A_L : ABox Unit Unit ℕ := .concept clashConcept 0 :: A₀
  let A_R : ABox Unit Unit ℕ := .concept (.atom ()) 0 :: A₀
  let A_L' : ABox Unit Unit ℕ := [.concept (.atom ()) 0, .concept (.not (.atom ())) 0] ++ A_L
  have hExp1 : Expansion Unit Unit A₀ [A_L, A_R] :=
    Expansion.disj (by simp [A₀])
      (by intro h; simp only [A₀, List.mem_singleton, Assertion.concept.injEq] at h; cases h.1)
      (by intro h; simp only [A₀, List.mem_singleton, Assertion.concept.injEq] at h; cases h.1)
  have hStep1 : Step (initialConcept disjConcept 0) {A_L, A_R} := by
    refine ⟨A₀, by simp [initialConcept, A₀], [A_L, A_R], hExp1, ?_⟩
    ext B
    simp [initialConcept, A₀]
  have hExp2 : Expansion Unit Unit A_L [A_L'] :=
    Expansion.conj (by simp [A_L]) (by simp [A_L, A₀, clashConcept, disjConcept, Proposition.and])
  have hStep2 : Step ({A_L, A_R} : Branches Unit Unit) {A_L', A_R} := by
    have hNe : A_L ≠ A_R := by
      intro h
      have hmem : Assertion.concept clashConcept 0 ∈ A_R := h ▸ (by simp [A_L])
      simp [A_R, A₀, clashConcept, disjConcept, Proposition.and] at hmem
    refine ⟨A_L, by simp, [A_L'], hExp2, ?_⟩
    ext B
    by_cases hB : B = A_L
    · subst hB
      have hNe' : A_L ≠ A_L' := by
        intro h
        have hmem : Assertion.concept (.atom ()) 0 ∈ A_L := h ▸ (by simp [A_L'])
        simp [A_L, A₀, clashConcept, disjConcept, Proposition.and] at hmem
      simp [hNe, hNe']
    · simp [hB, or_comm]
  have hCompL : Complete A_L' := by
    rintro ⟨Bs, hE⟩
    cases hE with
    | conj h missing =>
      simp only [A_L', A_L, A₀, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, Assertion.concept.injEq] at h
      rcases h with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, rfl⟩ | ⟨hEq, _⟩
      · cases hEq
      · cases hEq
      · injection hEq with h1
        injection h1 with hC hD
        injection hC with hC'
        injection hD with hD'
        subst hC'; subst hD'
        exact missing ⟨by simp [A_L'], by simp [A_L']⟩
      · cases hEq
    | disj h missingC _ =>
      simp only [A_L', A_L, A₀, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, Assertion.concept.injEq] at h
      rcases h with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, rfl⟩
      · cases hEq
      · cases hEq
      · cases hEq
      · injection hEq with hC hD
        subst hC; subst hD
        exact missingC (by simp [A_L', A_L])
    | existsRole h _ _ =>
      simp only [A_L', A_L, A₀, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, Assertion.concept.injEq] at h
      rcases h with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ <;> cases hEq
    | forallRole _ hEdge _ =>
      simp [A_L', A_L, A₀] at hEdge
  have hCompR : Complete A_R := by
    rintro ⟨Bs, hE⟩
    cases hE with
    | conj h _ =>
      simp only [A_R, A₀, List.mem_cons, List.not_mem_nil, or_false, Assertion.concept.injEq] at h
      rcases h with ⟨hEq, _⟩ | ⟨hEq, _⟩ <;> cases hEq
    | disj h _ missingD =>
      simp only [A_R, A₀, List.mem_cons, List.not_mem_nil, or_false, Assertion.concept.injEq] at h
      rcases h with ⟨hEq, _⟩ | ⟨hEq, rfl⟩
      · cases hEq
      · injection hEq with hC hD
        subst hC; subst hD
        exact missingD (by simp [A_R])
    | existsRole h _ _ =>
      simp only [A_R, A₀, List.mem_cons, List.not_mem_nil, or_false, Assertion.concept.injEq] at h
      rcases h with ⟨hEq, _⟩ | ⟨hEq, _⟩ <;> cases hEq
    | forallRole _ hEdge _ =>
      simp [A_R, A₀] at hEdge
  have hTerm : Terminal ({A_L', A_R} : Branches Unit Unit) := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact hCompL
    · exact hCompR
  have hAcc : Accepts ({A_L', A_R} : Branches Unit Unit) := by
    refine ⟨A_R, by simp, ?_⟩
    rintro ⟨_, _, _, hNeg⟩
    simp [A_R, A₀, disjConcept] at hNeg
  have hInit := (tableau_correct.{0, 0, 0} Unit Unit ()).2.2 disjConcept 0 hNNF
  have hReach : Relation.ReflTransGen Step (initialConcept disjConcept 0) {A_L', A_R} :=
    Relation.ReflTransGen.head hStep1 (Relation.ReflTransGen.single hStep2)
  have hMain := ((tableau_correct.{0, 0, 0} Unit Unit ()).2.1 _ hInit.1).2.2 {A_L', A_R} hReach
  exact hInit.2.mp ((hMain.2.2 hTerm).mp hAcc)

-- Cyclic initial ABox `{r(0, 0), (∀r.p)(0)}`: one `forallRole` step reaches a complete open ABox.
example : CollectionConsistent.{0, 0, 0}
    ({[.role () 0 0, .concept (dynBox () (.atom ())) 0]} : Branches Unit Unit) := by
  classical
  let A₀ : ABox Unit Unit ℕ := [.role () 0 0, .concept (dynBox () (.atom ())) 0]
  let A₁ : ABox Unit Unit ℕ := .concept (.atom ()) 0 :: A₀
  have hNNF : NNFBranches ({A₀} : Branches Unit Unit) := by
    intro A hA C x hCx
    simp only [Finset.mem_singleton] at hA
    subst hA
    simp only [A₀, List.mem_cons, List.not_mem_nil, or_false] at hCx
    rcases hCx with h1 | h2
    · cases h1
    · cases h2
      exact .forallRole () (.atom ())
  have hExp : Expansion Unit Unit A₀ [A₁] :=
    Expansion.forallRole (r := ()) (x := 0) (by simp [A₀]) (by simp [A₀])
      (by intro h; simp only [A₀, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h1 | h2
          · cases h1
          · cases h2)
  have hStep : Step ({A₀} : Branches Unit Unit) {A₁} := by
    refine ⟨A₀, by simp, [A₁], hExp, ?_⟩
    ext B
    simp
  have hTerm : Terminal ({A₁} : Branches Unit Unit) := by
    intro A hA
    simp only [Finset.mem_singleton] at hA
    subst hA
    rintro ⟨Bs, hE⟩
    cases hE with
    | conj h _ =>
      simp only [A₁, A₀, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h1 | h2 | h3 <;> first | cases h1 | cases h2 | cases h3
    | disj h _ _ =>
      simp only [A₁, A₀, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h1 | h2 | h3 <;> first | cases h1 | cases h2 | cases h3
    | existsRole h _ _ =>
      simp only [A₁, A₀, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h1 | h2 | h3 <;> first | cases h1 | cases h2 | cases h3
    | forallRole h hEdge missing =>
      simp only [A₁, A₀, List.mem_cons, List.not_mem_nil, or_false] at h hEdge
      rcases h with h1 | h2 | h3
      · cases h1
      · cases h2
      · injection h3 with hBox hx
        subst hx
        injection hBox with hTri
        injection hTri with hr hCs
        subst hr
        have hNot := congrFun hCs PUnit.unit
        change Proposition.not _ = Proposition.not (.atom ()) at hNot
        injection hNot with hC
        subst hC
        rcases hEdge with h4 | h5 | h6
        · cases h4
        · cases h5
          exact missing (by simp [A₁])
        · cases h6
  have hAcc : Accepts ({A₁} : Branches Unit Unit) := by
    refine ⟨A₁, by simp, ?_⟩
    rintro ⟨_, _, _, hNeg⟩
    simp only [A₁, A₀, List.mem_cons, List.not_mem_nil, or_false] at hNeg
    rcases hNeg with h1 | h2 | h3 <;> first | cases h1 | cases h2 | cases h3
  have hMain := ((tableau_correct.{0, 0, 0} Unit Unit ()).2.1 {A₀} hNNF).2.2
    {A₁} (Relation.ReflTransGen.single hStep)
  exact (hMain.2.2 hTerm).mp hAcc

-- Modal existential/universal interaction: `∃r.p ⊓ ∀r.¬p` is unsatisfiable via all three rules.
private abbrev modalClash : CUnit :=
  (dynDiamond () (Proposition.atom () : CUnit)).and
    (dynBox () (Proposition.not (Proposition.atom () : CUnit)))

example : ¬ ConceptSatisfiable.{0, 0, 0} ([] : TBox Unit Unit) modalClash := by
  classical
  have hNNF : IsNNF Unit Unit modalClash :=
    .conj (.existsRole () (.atom ())) (.forallRole () (.negAtom ()))
  let A₀ : ABox Unit Unit ℕ := [.concept modalClash 0]
  let A₁ : ABox Unit Unit ℕ :=
    [.concept (dynDiamond () (Proposition.atom () : CUnit)) 0,
     .concept (dynBox () (Proposition.not (Proposition.atom () : CUnit))) 0] ++ A₀
  let A₂ : ABox Unit Unit ℕ := [.concept (.atom ()) 1, .role () 0 1] ++ A₁
  let A₃ : ABox Unit Unit ℕ := .concept (.not (.atom ())) 1 :: A₂
  have hStep1 : Step (initialConcept modalClash 0) {A₁} := by
    have hMiss : ¬ (Assertion.concept (dynDiamond () (Proposition.atom () : CUnit)) 0 ∈ A₀ ∧
        Assertion.concept (dynBox () (Proposition.not (Proposition.atom () : CUnit))) 0 ∈ A₀) := by
      rintro ⟨h1, _⟩
      simp only [A₀, List.mem_singleton, Assertion.concept.injEq] at h1
      cases h1.1
    refine ⟨A₀, by simp [initialConcept, A₀], [A₁], Expansion.conj (by simp [A₀]) hMiss, ?_⟩
    ext B; simp [initialConcept, A₀]
  have hFresh : Fresh (ConceptName := Unit) (Role := Unit) 1 A₁ := by
    intro α hα
    simp only [A₁, A₀, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hα
    rcases hα with rfl | rfl | rfl <;> decide
  have hStep2 : Step ({A₁} : Branches Unit Unit) {A₂} := by
    refine ⟨A₁, by simp, [A₂],
      Expansion.existsRole (by simp [A₁]) (by simp [A₁, A₀]) hFresh, ?_⟩
    ext B; simp
  have hStep3 : Step ({A₂} : Branches Unit Unit) {A₃} := by
    have hMiss : Assertion.concept (.not (.atom ())) 1 ∉ A₂ := by
      intro h
      simp only [A₂, A₁, A₀, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with h1 | h2 | h3 | h4 | h5
      · cases h1
      · cases h2
      · cases h3
      · cases h4
      · cases h5
    refine ⟨A₂, by simp, [A₃],
      Expansion.forallRole (r := ()) (x := 0) (by simp [A₂, A₁]) (by simp [A₂]) hMiss, ?_⟩
    ext B; simp
  have hReach : Relation.ReflTransGen Step (initialConcept modalClash 0) {A₃} :=
    Relation.ReflTransGen.head hStep1
      (Relation.ReflTransGen.head hStep2 (Relation.ReflTransGen.single hStep3))
  have hInit := (tableau_correct.{0, 0, 0} Unit Unit ()).2.2 modalClash 0 hNNF
  have hMain := ((tableau_correct.{0, 0, 0} Unit Unit ()).2.1 _ hInit.1).2.2 {A₃} hReach
  have hIncon : ¬ CollectionConsistent.{0, 0, 0} ({A₃} : Branches Unit Unit) := by
    rintro ⟨A, hA, I, _, hM⟩
    simp only [Finset.mem_singleton] at hA
    subst hA
    exact hM (.concept (.not (.atom ())) 1) (by simp [A₃])
      (hM (.concept (.atom ()) 1) (by simp [A₃, A₂]))
  exact mt hInit.2.mpr (mt hMain.2.1.mpr hIncon)

-- `Accepts` holds on the unexpanded unsatisfiable branch `[(p ⊓ ¬p)(0)]`, which has no clash yet.
example : Accepts (initialConcept clashConcept 0) := by
  refine ⟨[.concept clashConcept 0], by simp [initialConcept], ?_⟩
  rintro ⟨_, _, hPos, _⟩
  simp only [List.mem_singleton, Assertion.concept.injEq] at hPos
  cases hPos.1

-- Direct termination test 1: a matching successor and filler block `existsRole` from firing again.
example :
    let A₀ : ABox Unit Unit ℕ := [.concept (dynDiamond () (Proposition.atom () : CUnit)) 0]
    let A₁ : ABox Unit Unit ℕ := [.concept (.atom ()) 1, .role () 0 1] ++ A₀
    Expansion Unit Unit A₀ [A₁] ∧ Complete A₁ ∧ ¬ ∃ T, Step ({A₁} : Branches Unit Unit) T := by
  intro A₀ A₁
  have hFresh1 : Fresh (ConceptName := Unit) (Role := Unit) 1 A₀ := by
    intro α hα
    simp only [A₀, List.mem_singleton] at hα
    subst hα
    decide
  have hExp : Expansion Unit Unit A₀ [A₁] :=
    Expansion.existsRole (by simp [A₀]) (by simp [A₀]) hFresh1
  have hComp : Complete A₁ := by
    rintro ⟨Bs, hE⟩
    cases hE with
    | conj h _ =>
      simp only [A₁, A₀, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with h1 | h2 | h3 <;> first | cases h1 | cases h2 | cases h3
    | disj h _ _ =>
      simp only [A₁, A₀, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with h1 | h2 | h3 <;> first | cases h1 | cases h2 | cases h3
    | existsRole h missing _ =>
      simp only [A₁, A₀, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with h1 | h2 | h3
      · cases h1
      · cases h2
      · injection h3 with hDia hx
        subst hx
        injection hDia with hr hCs
        subst hr
        have hC := congrFun hCs PUnit.unit
        change _ = Proposition.atom () at hC
        subst hC
        exact missing ⟨1, by simp [A₁], by simp [A₁]⟩
    | forallRole h _ _ =>
      simp only [A₁, A₀, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with h1 | h2 | h3 <;> first | cases h1 | cases h2 | cases h3
  refine ⟨hExp, hComp, ?_⟩
  rintro ⟨T, A, hA, Bs, hE, _⟩
  simp only [Finset.mem_singleton] at hA
  subst hA
  exact hComp ⟨Bs, hE⟩

-- Contrast: an `r`-edge without the filler `p(1)` does not block `existsRole`.
example :
    let A : ABox Unit Unit ℕ :=
      [.concept (dynDiamond () (Proposition.atom () : CUnit)) 0, .role () 0 1]
    Expansion Unit Unit A [[.concept (.atom ()) 2, .role () 0 2] ++ A] := by
  intro A
  have hMiss : ¬ ∃ z : ℕ, Assertion.concept (.atom ()) z ∈ A ∧ Assertion.role () 0 z ∈ A := by
    rintro ⟨z, hz, _⟩
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h1 | h2 <;> first | cases h1 | cases h2
  have hFresh2 : Fresh (ConceptName := Unit) (Role := Unit) 2 A := by
    intro α hα
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl
    · decide
    · exact ⟨by decide, by decide⟩
  exact Expansion.existsRole (by simp [A]) hMiss hFresh2

-- Direct termination test 2a: `Step` when the single replacement child is already in the branch set.
example :
    let A : ABox Unit Unit ℕ := [.role () 0 0, .concept (dynBox () (.atom ())) 0]
    let B : ABox Unit Unit ℕ := .concept (.atom ()) 0 :: A
    let S : Branches Unit Unit := by classical exact {A, B}
    Step S {B} ∧ S.card = 2 ∧ ({B} : Branches Unit Unit).card = 1 := by
  classical
  intro A B S
  have hNe : A ≠ B := by
    intro h
    have hmem : Assertion.concept (.atom ()) 0 ∈ A := h ▸ (by simp [B])
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h2 <;> first | cases h1 | cases h2
  have hExp : Expansion Unit Unit A [B] :=
    Expansion.forallRole (r := ()) (x := 0) (by simp [A]) (by simp [A])
      (by intro h
          simp only [A, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h1 | h2 <;> first | cases h1 | cases h2)
  have hStep : Step S {B} := by
    refine ⟨A, by simp [S], [B], hExp, ?_⟩
    ext X
    by_cases hX : X = A
    · subst hX; simp [S, hNe]
    · simp [S, hX]
  refine ⟨hStep, ?_, Finset.card_singleton B⟩
  exact Finset.card_pair hNe

-- Direct termination test 2b: `Step` for `disj` when one or both children are already in the set.
example :
    let C : CUnit := (Proposition.atom ()).or (.not (.atom ()))
    let A : ABox Unit Unit ℕ := [.concept C 0]
    let B₁ : ABox Unit Unit ℕ := .concept (.atom ()) 0 :: A
    let B₂ : ABox Unit Unit ℕ := .concept (.not (.atom ())) 0 :: A
    let S₁ : Branches Unit Unit := by classical exact {A, B₁}
    let S₂ : Branches Unit Unit := by classical exact {A, B₁, B₂}
    let T : Branches Unit Unit := by classical exact {B₁, B₂}
    Step S₁ T ∧ Step S₂ T ∧ S₂.card = 3 ∧ T.card = 2 := by
  classical
  intro C A B₁ B₂ S₁ S₂ T
  have hNeA1 : A ≠ B₁ := by
    intro h
    have hmem : Assertion.concept (.atom ()) 0 ∈ A := h ▸ (by simp [B₁])
    simp only [A, C, List.mem_singleton, Assertion.concept.injEq] at hmem
    cases hmem.1
  have hNeA2 : A ≠ B₂ := by
    intro h
    have hmem : Assertion.concept (.not (.atom ())) 0 ∈ A := h ▸ (by simp [B₂])
    simp only [A, C, List.mem_singleton, Assertion.concept.injEq] at hmem
    cases hmem.1
  have hNe12 : B₁ ≠ B₂ := by
    intro h
    have hmem : Assertion.concept (.atom ()) 0 ∈ B₂ := h ▸ (by simp [B₁])
    simp only [B₂, A, C, List.mem_cons, List.not_mem_nil, or_false, Assertion.concept.injEq] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩ <;> first | cases h1 | cases h2
  have hExp : Expansion Unit Unit A [B₁, B₂] :=
    Expansion.disj (by simp [A, C])
      (by intro h; simp only [A, C, List.mem_singleton, Assertion.concept.injEq] at h; cases h.1)
      (by intro h; simp only [A, C, List.mem_singleton, Assertion.concept.injEq] at h; cases h.1)
  have hStep1 : Step S₁ T := by
    refine ⟨A, by simp [S₁], [B₁, B₂], hExp, ?_⟩
    ext X
    by_cases hX : X = A
    · subst hX; simp [S₁, T, hNeA1, hNeA2]
    · simp [S₁, T, hX, or_comm]
  have hStep2 : Step S₂ T := by
    refine ⟨A, by simp [S₂], [B₁, B₂], hExp, ?_⟩
    ext X
    by_cases hX : X = A
    · subst hX; simp [S₂, T, hNeA1, hNeA2]
    · simp only [S₂, T, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, hX,
        false_or]
      tauto
  refine ⟨hStep1, hStep2, ?_, Finset.card_pair hNe12⟩
  have hNotMem : A ∉ T := by simp [T, hNeA1, hNeA2]
  have hS2Eq : S₂ = insert A T := by
    ext X; simp [S₂, T]
  rw [hS2Eq, Finset.card_insert_of_notMem hNotMem, Finset.card_pair hNe12]

end ALCTableauTest

open Cslib.Logic.Modal.ALC Cslib.Logic.Modal.ALC.TableauWanted
open scoped Cslib.Logic

-- An empty ABox is one open branch, not an empty collection of branches.
example : Run ([] : ABox Bool Unit ℕ) true := by
  refine ⟨by simp [NNFBox], {[]}, .refl, ?_, ?_⟩
  · simp only [Terminal, Finset.mem_singleton, forall_eq, Complete]
    rintro ⟨_, h⟩
    cases h <;> simp_all
  · simp [Accepts, Open, Closed]

-- An atomic clash at the same individual forces a negative answer without an expansion.
example : Run ([.concept (.atom true) 0, .concept (.not (.atom true)) 0] : ABox Bool Unit ℕ)
    false := by
  refine ⟨?_, _, .refl, ?_, ?_⟩
  · intro C x hx
    simp at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .atom true
    · exact .negAtom true
  · simp only [Terminal, Finset.mem_singleton, forall_eq, Complete]
    rintro ⟨_, h⟩
    cases h with
    | conj h _ | disj h _ _ | existsRole h _ _ | forallRole h _ _ =>
      rcases List.mem_cons.mp h with h | h
      · cases h
      · cases List.mem_singleton.mp h
  · simp [Accepts, Open, Closed]

-- A concept query for a disjunction branches, replacing rather than retaining the root.
open scoped Classical in
example :
    let C : Concept Bool Unit := .or (.atom true) (.atom false)
    Step (initialConcept C 0)
      { ([.concept (.atom true) 0, .concept C 0] : ABox Bool Unit ℕ),
        [.concept (.atom false) 0, .concept C 0] } := by
  dsimp only
  refine ⟨_, Finset.mem_singleton_self _, _, .disj (C := .atom true) (D := .atom false)
    (x := 0) (by simp) (by simp) (by simp), ?_⟩
  simp [initialConcept]

-- The conjunction rule still applies if just one conjunct is present.
example :
    let C : Concept Bool Unit := .atom true
    let D : Concept Bool Unit := .atom false
    let A : ABox Bool Unit ℕ := [.concept (C.and D) 0, .concept C 0]
    Expansion Bool Unit A [[.concept C 0, .concept D 0] ++ A] := by
  dsimp only
  apply Expansion.conj (by simp)
  rintro ⟨_, h⟩
  rcases List.mem_cons.mp h with h | h
  · cases h
  · cases List.mem_singleton.mp h

-- A role target that lacks the filler does not supply a witness for the existential.
example :
    let C : Concept Bool Unit := .atom false
    let A : ABox Bool Unit ℕ := [.concept (d⟨()⟩C) 0, .role () 0 1]
    Expansion Bool Unit A [[.concept C 2, .role () 0 2] ++ A] := by
  dsimp only
  apply Expansion.existsRole
  · simp
  · rintro ⟨z, hz, _⟩
    rcases List.mem_cons.mp hz with h | h
    · cases h
    · cases List.mem_singleton.mp h
  · simp [Fresh]

-- An edge makes the universal restriction applicable, even without an existential.
example :
    let C : Concept Bool Unit := .atom false
    let A : ABox Bool Unit ℕ := [.concept (d[()]C) 0, .role () 0 1]
    ¬ Complete A := by
  intro C A h
  apply h
  exact ⟨_, .forallRole (C := C) (r := ()) (x := 0) (y := 1) (by simp [A]) (by simp [A])
    (by simp [A])⟩

-- Pushing negation through an existential restriction flips the modality and the atom.
example : normalize false true (d⟨()⟩(.atom true : Concept Bool Unit)).not =
    (d[()](.not (.atom true) : Concept Bool Unit), 10) := rfl
