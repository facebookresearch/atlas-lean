/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Union
public import MathlibExt.Logic.ResolutionRefutation

/-!
# McMillan labels of a resolution refutation

Given two sets `A` and `B` of non-tautological finite set-valued clauses and a resolution
refutation `G` of `A ∪ B` (as specified by
`MathlibExt.Logic.ResolutionRefutationWanted.resolutionRefutation`), the McMillan labeling
assigns one Boolean gate to each vertex of `G`:

- A source `C ∈ A` receives the disjunction of its literals whose variable occurs in both `A`
  and `B` (the empty disjunction evaluates to `false`); any other source receives `true`.
- A resolution vertex with parents `D`, `E` and pivot `x` receives the disjunction of the parent
  gates when `x` occurs in `A` and not in `B`, and their conjunction otherwise.

Binary gates refer to their two parent vertices rather than copying subformulas, and the output
vertex is the empty clause `∅`.

## References

* [K. L. McMillan, *Interpolation and SAT-Based Model Checking*
  (§2, Definition 2, p. 3)][mcmillan2003interpolation]
-/

@[expose] public section

namespace MathlibExt.Logic.McMillanLabels

open MathlibExt.Logic.ResolutionRefutationWanted

-- Variables occurring (with either sign) in at least one clause of a clause set `F`.
@[nolint docBlame]
def clauseSetVars {Var : Type*} (F : Set (Clause Var)) : Set Var :=
  { x : Var | ∃ C ∈ F, ∃ b : Bool, (x, b) ∈ C }

-- Shared (global) variables occurring in both `A` and `B`.
@[nolint docBlame]
def sharedVars {Var : Type*} (A B : Set (Clause Var)) : Set Var :=
  clauseSetVars A ∩ clauseSetVars B

-- Variables local to `A`, i.e., occurring in `A` and not in `B`.
@[nolint docBlame]
def localVars {Var : Type*} (A B : Set (Clause Var)) : Set Var :=
  clauseSetVars A \ clauseSetVars B

-- Literals of a clause `C` whose variable belongs to `sharedVars A B`.
@[nolint docBlame]
noncomputable def sharedLiterals {Var : Type*} (A B : Set (Clause Var)) (C : Clause Var) :
    Clause Var :=
  open Classical in C.filter (fun l => l.1 ∈ sharedVars A B)

-- A Boolean gate attached to a vertex of a set-clause resolution DAG. Binary gates reference
-- their two parent vertices rather than copying subformulas.
@[nolint docBlame]
inductive McMillanGate (Var : Type*) where
  | top
  | literalDisj (literals : Clause Var)
  | disj (left right : Clause Var)
  | conj (left right : Clause Var)

-- Decidable equality for `McMillanGate Var` when `Var` has decidable equality.
@[nolint docBlame]
instance instDecidableEqMcMillanGate {Var : Type*} [DecidableEq Var] :
    DecidableEq (McMillanGate Var)
  | .top, .top => isTrue rfl
  | .literalDisj l₁, .literalDisj l₂ =>
      if h : l₁ = l₂ then isTrue (h ▸ rfl)
      else isFalse (fun heq => h (McMillanGate.literalDisj.inj heq))
  | .disj d₁ e₁, .disj d₂ e₂ =>
      if hd : d₁ = d₂ then
        if he : e₁ = e₂ then isTrue (hd ▸ he ▸ rfl)
        else isFalse (fun heq => he (McMillanGate.disj.inj heq).2)
      else isFalse (fun heq => hd (McMillanGate.disj.inj heq).1)
  | .conj d₁ e₁, .conj d₂ e₂ =>
      if hd : d₁ = d₂ then
        if he : e₁ = e₂ then isTrue (hd ▸ he ▸ rfl)
        else isFalse (fun heq => he (McMillanGate.conj.inj heq).2)
      else isFalse (fun heq => hd (McMillanGate.conj.inj heq).1)
  | .top, .literalDisj _ | .top, .disj _ _ | .top, .conj _ _
  | .literalDisj _, .top | .literalDisj _, .disj _ _ | .literalDisj _, .conj _ _
  | .disj _ _, .top | .disj _ _, .literalDisj _ | .disj _ _, .conj _ _
  | .conj _ _, .top | .conj _ _, .literalDisj _ | .conj _ _, .disj _ _ =>
      isFalse (fun h => by cases h)

-- Variables occurring in a single gate.
@[nolint docBlame]
def McMillanGate.vars {Var : Type*} [DecidableEq Var] : McMillanGate Var → Finset Var
  | .literalDisj ls => ls.image Prod.fst
  | _ => ∅

-- A Boolean gate assignment to vertices of a resolution DAG, together with its output vertex.
@[nolint docBlame]
structure McMillanLabeling (Var : Type*) where
  gate : Clause Var → Option (McMillanGate Var)
  output : Clause Var

attribute [nolint docBlame] McMillanLabeling.gate McMillanLabeling.output

-- Evaluate the gate at vertex `C` under valuation `v`, recursing along decreasing `G.rank`.
-- An unassigned vertex or a binary reference that does not decrease `G.rank` evaluates to `false`.
@[nolint docBlame]
def McMillanLabeling.evalAt {Var : Type*} (G : RefutationShape Var)
    (L : McMillanLabeling Var) (v : Var → Bool) (C : Clause Var) : Bool :=
  match L.gate C with
  | none => false
  | some .top => true
  | some (.literalDisj ls) => decide (∃ l ∈ ls, v l.1 = l.2)
  | some (.disj D E) =>
      if G.rank D < G.rank C ∧ G.rank E < G.rank C then
        L.evalAt G v D || L.evalAt G v E
      else false
  | some (.conj D E) =>
      if G.rank D < G.rank C ∧ G.rank E < G.rank C then
        L.evalAt G v D && L.evalAt G v E
      else false
termination_by G.rank C

-- One-step unfolding equation for `McMillanLabeling.evalAt`.
theorem McMillanLabeling.evalAt_eq {Var : Type*} (G : RefutationShape Var)
    (L : McMillanLabeling Var) (v : Var → Bool) (C : Clause Var) :
    L.evalAt G v C =
      match L.gate C with
      | none => false
      | some .top => true
      | some (.literalDisj ls) => decide (∃ l ∈ ls, v l.1 = l.2)
      | some (.disj D E) =>
          if G.rank D < G.rank C ∧ G.rank E < G.rank C then
            L.evalAt G v D || L.evalAt G v E
          else false
      | some (.conj D E) =>
          if G.rank D < G.rank C ∧ G.rank E < G.rank C then
            L.evalAt G v D && L.evalAt G v E
          else false := by
  rw [McMillanLabeling.evalAt]

-- Evaluate the output gate of `L` under valuation `v`.
@[nolint docBlame]
def McMillanLabeling.eval {Var : Type*} (G : RefutationShape Var)
    (L : McMillanLabeling Var) (v : Var → Bool) : Bool :=
  L.evalAt G v L.output

-- Variables occurring across all gates assigned to vertices of `G`.
@[nolint docBlame]
def McMillanLabeling.vars {Var : Type*} [DecidableEq Var] (G : RefutationShape Var)
    (L : McMillanLabeling Var) : Finset Var :=
  G.verts.biUnion fun C =>
    match L.gate C with
    | some g => g.vars
    | none => ∅

-- Resolution step data `(x, D, E)` at a vertex `C` of `G`: `D` carries `(x, true)`, `E` carries
-- `(x, false)`, `G.pred C = {D, E}`, `D ≠ E`, and `C = resolvent x D E`.
@[nolint docBlame]
def IsResolutionStep {Var : Type*} [DecidableEq Var] (G : RefutationShape Var)
    (C : Clause Var) (step : Var × Clause Var × Clause Var) : Prop :=
  G.pred C = {step.2.1, step.2.2} ∧ step.2.1 ≠ step.2.2 ∧
    (step.1, true) ∈ step.2.1 ∧ (step.1, false) ∈ step.2.2 ∧
    C = resolvent step.1 step.2.1 step.2.2

-- Every non-source vertex of a set-clause resolution refutation has a unique pivot variable and
-- ordered pair of parents.
theorem existsUnique_resolutionStep {Var : Type*} [DecidableEq Var]
    {F : Set (Clause Var)} {hF : ∀ C ∈ F, IsNonTautological C}
    {G : RefutationShape Var} (hG : (resolutionRefutation Var F hF).val G)
    {C : Clause Var} (hC : C ∈ G.verts) (hpred : G.pred C ≠ ∅) :
    ∃! step : Var × Clause Var × Clause Var, IsResolutionStep G C step := by
  have hspec := ((resolutionRefutation Var F hF).property G).mp hG
  have hntC : IsNonTautological C := hspec.1 C hC
  rcases hspec.2.2.2.1 C hC with ⟨hpe, _⟩ | ⟨x₁, D₁, E₁, hpred₁, hne₁, hx₁p, hx₁n, hres₁⟩
  · exact absurd hpe hpred
  refine ⟨(x₁, D₁, E₁), ⟨hpred₁, hne₁, hx₁p, hx₁n, hres₁⟩, ?_⟩
  rintro ⟨x₂, D₂, E₂⟩ ⟨hpred₂, hne₂, hx₂p, hx₂n, _⟩
  have hpair : ({D₂, E₂} : Finset (Clause Var)) = {D₁, E₁} := hpred₂.symm.trans hpred₁
  have hD₂ : D₂ = D₁ ∨ D₂ = E₁ := by
    have : D₂ ∈ ({D₁, E₁} : Finset (Clause Var)) := hpair ▸ by simp
    simpa using this
  have hE₂ : E₂ = D₁ ∨ E₂ = E₁ := by
    have : E₂ ∈ ({D₁, E₁} : Finset (Clause Var)) := hpair ▸ by simp
    simpa using this
  rcases hD₂ with rfl | rfl
  · rcases hE₂ with hEq | rfl
    · exact absurd hEq.symm hne₂
    · have hx : x₂ = x₁ := by
        by_contra hxne
        have hp : (x₂, true) ∈ C := by
          rw [hres₁, resolvent]
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp [hxne], hx₂p⟩)
        have hn : (x₂, false) ∈ C := by
          rw [hres₁, resolvent]
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by simp [hxne], hx₂n⟩)
        exact hntC x₂ hp hn
      subst hx
      rfl
  · rcases hE₂ with rfl | hEq
    · have hp : (x₂, true) ∈ C := by
        rw [hres₁, resolvent]
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by simp, hx₂p⟩)
      have hn : (x₂, false) ∈ C := by
        rw [hres₁, resolvent]
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp, hx₂n⟩)
      exact absurd hn (hntC x₂ hp)
    · exact absurd hEq.symm hne₂

/-- **McMillan labels of a resolution refutation.** Fix a set `Var` of propositional variables
with decidable equality, two sets `A, B : Set (Clause Var)` of non-tautological finite
set-valued clauses (witnessed by `hAB`), and a resolution refutation `G` of `A ∪ B` (witnessed by
`hG : (resolutionRefutation Var (A ∪ B) hAB).val G`). Write `S = sharedVars A B` for the shared
variables occurring in both `A` and `B`, and `U = localVars A B` for the variables occurring in
`A` and not in `B`.

This assigns one Boolean gate (`some I_C`) to each vertex `C ∈ G.verts`, and `none` outside
`G.verts`, respecting the topological order given by `G.rank` (every binary gate refers to parent
vertices of strictly smaller rank):

- At a source `C ∈ G.verts` (`G.pred C = ∅`) with `C ∈ A`, the gate is
  `McMillanGate.literalDisj (sharedLiterals A B C)`, the disjunction of the literals in `C` whose
  variable belongs to `S`; the empty disjunction evaluates to `false`. At any other source
  (`C ∉ A`), the gate is `McMillanGate.top` (`true`). Thus a source in `A ∩ B` uses the first
  case.
- At a resolution vertex `C ∈ G.verts` (`G.pred C ≠ ∅`) with uniquely determined pivot `x` and
  parents `D, E` ordered by pivot sign (`G.pred C = {D, E}`, `D ≠ E`, `(x, true) ∈ D`,
  `(x, false) ∈ E`, `C = resolvent x D E`), the gate is `McMillanGate.disj D E` (`I_D ∨ I_E`) if
  `x ∈ U`, and `McMillanGate.conj D E` (`I_D ∧ I_E`) otherwise; in particular, a shared pivot
  uses conjunction.

The output vertex is the empty-clause sink `∅` (giving gate `I_∅`); when `∅` is itself a source,
its gate follows the source rule (empty disjunction when `∅ ∈ A`, and `top` otherwise). Binary
gates reference their two parent vertices rather than copying the formulas representing them. The
`Option` return value outside `G.verts`, the pivot-sign ordering of binary-gate operands, and the
rank witness from `RefutationShape` are conventions of this Lean encoding.

Source: [K. L. McMillan, *Interpolation and SAT-Based Model Checking*
(§2, p. 2 and Definition 2, p. 3)][mcmillan2003interpolation],
for pivot variables, global and left-local variables, global-literal disjunctions, Boolean circuit
gates per proof vertex, root and resolution labels, and the empty-clause output. -/
public noncomputable def mcmillanLabels (Var : Type*) [DecidableEq Var]
    (A B : Set (Clause Var)) (hAB : ∀ C ∈ A ∪ B, IsNonTautological C)
    (G : RefutationShape Var) (hG : (resolutionRefutation Var (A ∪ B) hAB).val G) :
    McMillanLabeling Var where
  gate C :=
    open Classical in
    if hC : C ∈ G.verts then
      if hpred : G.pred C = ∅ then
        if C ∈ A then some (.literalDisj (sharedLiterals A B C))
        else some .top
      else
        let step := Classical.choose (existsUnique_resolutionStep hG hC hpred)
        if step.1 ∈ localVars A B then some (.disj step.2.1 step.2.2)
        else some (.conj step.2.1 step.2.2)
    else none
  output := ∅

@[simp]
theorem mem_sharedLiterals {Var : Type*} {A B : Set (Clause Var)} {C : Clause Var}
    {l : Var × Bool} :
    l ∈ sharedLiterals A B C ↔ l ∈ C ∧ l.1 ∈ sharedVars A B := by
  classical
  simp [sharedLiterals]

@[simp]
theorem mcmillanLabels_output {Var : Type*} [DecidableEq Var]
    {A B : Set (Clause Var)} {hAB : ∀ C ∈ A ∪ B, IsNonTautological C}
    {G : RefutationShape Var} (hG : (resolutionRefutation Var (A ∪ B) hAB).val G) :
    (mcmillanLabels Var A B hAB G hG).output = ∅ :=
  rfl

theorem mcmillanLabels_gate_of_not_mem {Var : Type*} [DecidableEq Var]
    {A B : Set (Clause Var)} {hAB : ∀ C ∈ A ∪ B, IsNonTautological C}
    {G : RefutationShape Var} (hG : (resolutionRefutation Var (A ∪ B) hAB).val G)
    {C : Clause Var} (hC : C ∉ G.verts) :
    (mcmillanLabels Var A B hAB G hG).gate C = none := by
  classical
  simp [mcmillanLabels, hC]

theorem mcmillanLabels_gate_source_mem_left {Var : Type*} [DecidableEq Var]
    {A B : Set (Clause Var)} {hAB : ∀ C ∈ A ∪ B, IsNonTautological C}
    {G : RefutationShape Var} (hG : (resolutionRefutation Var (A ∪ B) hAB).val G)
    {C : Clause Var} (hC : C ∈ G.verts) (hpred : G.pred C = ∅) (hA : C ∈ A) :
    (mcmillanLabels Var A B hAB G hG).gate C = some (.literalDisj (sharedLiterals A B C)) := by
  classical
  simp [mcmillanLabels, hC, hpred, hA]

theorem mcmillanLabels_gate_source_not_mem_left {Var : Type*} [DecidableEq Var]
    {A B : Set (Clause Var)} {hAB : ∀ C ∈ A ∪ B, IsNonTautological C}
    {G : RefutationShape Var} (hG : (resolutionRefutation Var (A ∪ B) hAB).val G)
    {C : Clause Var} (hC : C ∈ G.verts) (hpred : G.pred C = ∅) (hA : C ∉ A) :
    (mcmillanLabels Var A B hAB G hG).gate C = some .top := by
  classical
  simp [mcmillanLabels, hC, hpred, hA]

private theorem choose_resolutionStep_eq {Var : Type*} [DecidableEq Var]
    {A B : Set (Clause Var)} {hAB : ∀ C ∈ A ∪ B, IsNonTautological C}
    {G : RefutationShape Var} (hG : (resolutionRefutation Var (A ∪ B) hAB).val G)
    {C D E : Clause Var} {x : Var} (hC : C ∈ G.verts) (hpred : G.pred C = {D, E})
    (hne : D ≠ E) (hxp : (x, true) ∈ D) (hxn : (x, false) ∈ E) (hres : C = resolvent x D E) :
    Classical.choose (existsUnique_resolutionStep hG hC (by simp [hpred])) = (x, D, E) := by
  have hu := existsUnique_resolutionStep hG hC (by simp [hpred])
  have hch : IsResolutionStep G C (Classical.choose hu) := (Classical.choose_spec hu).1
  have hgiven : IsResolutionStep G C (x, D, E) := ⟨hpred, hne, hxp, hxn, hres⟩
  exact ((Classical.choose_spec hu).2 (x, D, E) hgiven).symm

theorem mcmillanLabels_gate_resolve_local {Var : Type*} [DecidableEq Var]
    {A B : Set (Clause Var)} {hAB : ∀ C ∈ A ∪ B, IsNonTautological C}
    {G : RefutationShape Var} (hG : (resolutionRefutation Var (A ∪ B) hAB).val G)
    {C D E : Clause Var} {x : Var} (hC : C ∈ G.verts) (hpred : G.pred C = {D, E})
    (hne : D ≠ E) (hxp : (x, true) ∈ D) (hxn : (x, false) ∈ E) (hres : C = resolvent x D E)
    (hx : x ∈ localVars A B) :
    (mcmillanLabels Var A B hAB G hG).gate C = some (.disj D E) := by
  classical
  have hneEmpty : G.pred C ≠ ∅ := by simp [hpred]
  have hstep := choose_resolutionStep_eq hG hC hpred hne hxp hxn hres
  simp only [mcmillanLabels, dite_eq_left hC, dite_eq_right hneEmpty, hstep, ite_eq_left hx]

theorem mcmillanLabels_gate_resolve_not_local {Var : Type*} [DecidableEq Var]
    {A B : Set (Clause Var)} {hAB : ∀ C ∈ A ∪ B, IsNonTautological C}
    {G : RefutationShape Var} (hG : (resolutionRefutation Var (A ∪ B) hAB).val G)
    {C D E : Clause Var} {x : Var} (hC : C ∈ G.verts) (hpred : G.pred C = {D, E})
    (hne : D ≠ E) (hxp : (x, true) ∈ D) (hxn : (x, false) ∈ E) (hres : C = resolvent x D E)
    (hx : x ∉ localVars A B) :
    (mcmillanLabels Var A B hAB G hG).gate C = some (.conj D E) := by
  classical
  have hneEmpty : G.pred C ≠ ∅ := by simp [hpred]
  have hstep := choose_resolutionStep_eq hG hC hpred hne hxp hxn hres
  simp only [mcmillanLabels, dite_eq_left hC, dite_eq_right hneEmpty, hstep, ite_eq_right hx]

theorem mcmillanLabels_disj_parents {Var : Type*} [DecidableEq Var]
    {A B : Set (Clause Var)} {hAB : ∀ C ∈ A ∪ B, IsNonTautological C}
    {G : RefutationShape Var} (hG : (resolutionRefutation Var (A ∪ B) hAB).val G)
    {C D E : Clause Var}
    (hgate : (mcmillanLabels Var A B hAB G hG).gate C = some (.disj D E)) :
    D ∈ G.verts ∧ E ∈ G.verts ∧ G.rank D < G.rank C ∧ G.rank E < G.rank C := by
  classical
  have hspec := ((resolutionRefutation Var (A ∪ B) hAB).property G).mp hG
  by_cases hC : C ∈ G.verts
  · by_cases hpred : G.pred C = ∅
    · simp only [mcmillanLabels, dite_eq_left hC, dite_eq_left hpred] at hgate
      split_ifs at hgate <;> cases hgate
    · simp only [mcmillanLabels, dite_eq_left hC, dite_eq_right hpred] at hgate
      split_ifs at hgate with hx
      · have hpair := Option.some.inj hgate
        have hstep := (Classical.choose_spec (existsUnique_resolutionStep hG hC hpred)).1
        rcases McMillanGate.disj.inj hpair with ⟨hD, hE⟩
        have hDE : G.pred C = {D, E} := by rw [← hD, ← hE]; convert hstep.1
        have hDpred : D ∈ G.pred C := by rw [hDE]; simp
        have hEpred : E ∈ G.pred C := by rw [hDE]; simp
        exact ⟨hspec.2.1 C hC D hDpred, hspec.2.1 C hC E hEpred,
          hspec.2.2.1 C hC D hDpred, hspec.2.2.1 C hC E hEpred⟩
      · cases hgate
  · simp [mcmillanLabels, hC] at hgate

theorem mcmillanLabels_conj_parents {Var : Type*} [DecidableEq Var]
    {A B : Set (Clause Var)} {hAB : ∀ C ∈ A ∪ B, IsNonTautological C}
    {G : RefutationShape Var} (hG : (resolutionRefutation Var (A ∪ B) hAB).val G)
    {C D E : Clause Var}
    (hgate : (mcmillanLabels Var A B hAB G hG).gate C = some (.conj D E)) :
    D ∈ G.verts ∧ E ∈ G.verts ∧ G.rank D < G.rank C ∧ G.rank E < G.rank C := by
  classical
  have hspec := ((resolutionRefutation Var (A ∪ B) hAB).property G).mp hG
  by_cases hC : C ∈ G.verts
  · by_cases hpred : G.pred C = ∅
    · simp only [mcmillanLabels, dite_eq_left hC, dite_eq_left hpred] at hgate
      split_ifs at hgate <;> cases hgate
    · simp only [mcmillanLabels, dite_eq_left hC, dite_eq_right hpred] at hgate
      split_ifs at hgate with hx
      · cases hgate
      · have hpair := Option.some.inj hgate
        have hstep := (Classical.choose_spec (existsUnique_resolutionStep hG hC hpred)).1
        rcases McMillanGate.conj.inj hpair with ⟨hD, hE⟩
        have hDE : G.pred C = {D, E} := by rw [← hD, ← hE]; convert hstep.1
        have hDpred : D ∈ G.pred C := by rw [hDE]; simp
        have hEpred : E ∈ G.pred C := by rw [hDE]; simp
        exact ⟨hspec.2.1 C hC D hDpred, hspec.2.1 C hC E hEpred,
          hspec.2.2.1 C hC D hDpred, hspec.2.2.1 C hC E hEpred⟩
  · simp [mcmillanLabels, hC] at hgate

theorem mcmillanLabels_evalAt_source_mem_left {Var : Type*} [DecidableEq Var]
    {A B : Set (Clause Var)} {hAB : ∀ C ∈ A ∪ B, IsNonTautological C}
    {G : RefutationShape Var} (hG : (resolutionRefutation Var (A ∪ B) hAB).val G)
    (v : Var → Bool) {C : Clause Var} (hC : C ∈ G.verts) (hpred : G.pred C = ∅) (hA : C ∈ A) :
    (mcmillanLabels Var A B hAB G hG).evalAt G v C =
      decide (∃ l ∈ sharedLiterals A B C, v l.1 = l.2) := by
  rw [McMillanLabeling.evalAt, mcmillanLabels_gate_source_mem_left hG hC hpred hA]

theorem mcmillanLabels_evalAt_source_not_mem_left {Var : Type*} [DecidableEq Var]
    {A B : Set (Clause Var)} {hAB : ∀ C ∈ A ∪ B, IsNonTautological C}
    {G : RefutationShape Var} (hG : (resolutionRefutation Var (A ∪ B) hAB).val G)
    (v : Var → Bool) {C : Clause Var} (hC : C ∈ G.verts) (hpred : G.pred C = ∅) (hA : C ∉ A) :
    (mcmillanLabels Var A B hAB G hG).evalAt G v C = true := by
  rw [McMillanLabeling.evalAt, mcmillanLabels_gate_source_not_mem_left hG hC hpred hA]

theorem mcmillanLabels_evalAt_resolve_local {Var : Type*} [DecidableEq Var]
    {A B : Set (Clause Var)} {hAB : ∀ C ∈ A ∪ B, IsNonTautological C}
    {G : RefutationShape Var} (hG : (resolutionRefutation Var (A ∪ B) hAB).val G)
    (v : Var → Bool) {C D E : Clause Var} {x : Var} (hC : C ∈ G.verts)
    (hpred : G.pred C = {D, E}) (hne : D ≠ E) (hxp : (x, true) ∈ D) (hxn : (x, false) ∈ E)
    (hres : C = resolvent x D E) (hx : x ∈ localVars A B) :
    (mcmillanLabels Var A B hAB G hG).evalAt G v C =
      ((mcmillanLabels Var A B hAB G hG).evalAt G v D ||
        (mcmillanLabels Var A B hAB G hG).evalAt G v E) := by
  have hgate := mcmillanLabels_gate_resolve_local hG hC hpred hne hxp hxn hres hx
  have hpar := mcmillanLabels_disj_parents hG hgate
  conv_lhs => rw [McMillanLabeling.evalAt]
  simp [hgate, hpar.2.2.1, hpar.2.2.2]

theorem mcmillanLabels_evalAt_resolve_not_local {Var : Type*} [DecidableEq Var]
    {A B : Set (Clause Var)} {hAB : ∀ C ∈ A ∪ B, IsNonTautological C}
    {G : RefutationShape Var} (hG : (resolutionRefutation Var (A ∪ B) hAB).val G)
    (v : Var → Bool) {C D E : Clause Var} {x : Var} (hC : C ∈ G.verts)
    (hpred : G.pred C = {D, E}) (hne : D ≠ E) (hxp : (x, true) ∈ D) (hxn : (x, false) ∈ E)
    (hres : C = resolvent x D E) (hx : x ∉ localVars A B) :
    (mcmillanLabels Var A B hAB G hG).evalAt G v C =
      ((mcmillanLabels Var A B hAB G hG).evalAt G v D &&
        (mcmillanLabels Var A B hAB G hG).evalAt G v E) := by
  have hgate := mcmillanLabels_gate_resolve_not_local hG hC hpred hne hxp hxn hres hx
  have hpar := mcmillanLabels_conj_parents hG hgate
  conv_lhs => rw [McMillanLabeling.evalAt]
  simp [hgate, hpar.2.2.1, hpar.2.2.2]

theorem mcmillanLabels_eval {Var : Type*} [DecidableEq Var]
    {A B : Set (Clause Var)} {hAB : ∀ C ∈ A ∪ B, IsNonTautological C}
    {G : RefutationShape Var} (hG : (resolutionRefutation Var (A ∪ B) hAB).val G)
    (v : Var → Bool) :
    (mcmillanLabels Var A B hAB G hG).eval G v =
      (mcmillanLabels Var A B hAB G hG).evalAt G v ∅ :=
  rfl

end MathlibExt.Logic.McMillanLabels
