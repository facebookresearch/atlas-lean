/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.LTL.Basic
public import CSLibExt.Logics.LTL.FragmentBuchi

/-!
# Fair initial paths and fair LTL satisfaction

For a labelled transition system with initial states and a state labelling, paths are the
infinite runs, initial paths start in an initial state, atoms hold by label membership, and LTL
truth is the usual satisfaction relation. Fairness constraints translate to their LTL
formulas, an assumption is their conjunction, and fair satisfaction quantifies over the
initial paths that meet the assumption. Every component is defined by its specifying clause.
-/

@[expose] public section

namespace WantedExt.Logic.FairInitialPathsWanted

open Cslib.LTL

/-- The three kinds of LTL fairness constraint over propositional formulas.

- `unconditional C` takes one propositional response `C`: `C` must hold infinitely often.
- `strong B C` takes a propositional guard `B` and response `C`: if `B` holds infinitely
  often then `C` must hold infinitely often.
- `weak B C` takes a propositional guard `B` and response `C`: if `B` holds eventually
  always then `C` must hold infinitely often.

Strong and weak constraints are distinct constructors. -/
inductive FairnessConstraint (Atom : Type*) where
  | unconditional (C : PropFormula Atom)
  | strong (B C : PropFormula Atom)
  | weak (B C : PropFormula Atom)

/-- Path semantics and finite LTL fairness assumptions for a labelled transition system.

For a transition system `lts` with initial states `initial` and state labelling `labelling`,
this packages the run predicates `paths` (all infinite runs of `lts`) and `initialPaths` (the
runs in `paths` whose first state lies in `initial`); the valuation `valuation` making an
atom true at a state exactly when it belongs to that state's label set; LTL truth `holds` of
a formula on a run under that valuation; the translation `constraintFormula` of each fairness
constraint to an LTL formula (`G F C` unconditionally, `G F B → G F C` for strong constraints,
`F G B → G F C` for weak ones); finite fairness assumptions `assumptionFormula` as the
conjunction of the translations of a list of constraints (the empty assumption is truth); the
fair paths `fairPaths` (all infinite runs satisfying the assumption, read from the first
state); and satisfaction `satisfiesFair` under an assumption (every fair initial path
satisfies the formula).

Fair paths range over all infinite runs meeting the assumption, while system satisfaction
quantifies only over the fair initial paths. -/
structure FairPathSemantics {State Label Atom : Type*} (lts : Cslib.LTS State Label)
    (initial : Set State) (labelling : State → Set Atom) where
  paths : Set (ℕ → State)
  initialPaths : Set (ℕ → State)
  valuation : State → Atom → Prop
  holds : (ℕ → State) → Formula Atom → Prop
  constraintFormula : FairnessConstraint Atom → Formula Atom
  assumptionFormula : List (FairnessConstraint Atom) → Formula Atom
  fairPaths : List (FairnessConstraint Atom) → Set (ℕ → State)
  satisfiesFair : List (FairnessConstraint Atom) → Formula Atom → Prop
  paths_spec : ∀ run, run ∈ paths ↔ lts.OmegaRun run
  initialPaths_spec : ∀ run, run ∈ initialPaths ↔ run ∈ paths ∧ run 0 ∈ initial
  valuation_spec : ∀ s p, valuation s p ↔ p ∈ labelling s
  holds_spec : ∀ run φ, holds run φ ↔ Satisfies valuation run φ
  unconditional_spec : ∀ C,
    constraintFormula (.unconditional C) = Formula.always (Formula.eventually C.toLTL)
  strong_spec : ∀ B C,
    constraintFormula (.strong B C) =
      Formula.imp (Formula.always (Formula.eventually B.toLTL))
        (Formula.always (Formula.eventually C.toLTL))
  weak_spec : ∀ B C,
    constraintFormula (.weak B C) =
      Formula.imp (Formula.eventually (Formula.always B.toLTL))
        (Formula.always (Formula.eventually C.toLTL))
  assumptionFormula_spec : ∀ A,
    assumptionFormula A =
      A.foldr (fun c rest => Formula.and (constraintFormula c) rest) Formula.top
  fairPaths_spec : ∀ A run,
    run ∈ fairPaths A ↔ run ∈ paths ∧ holds run (assumptionFormula A)
  satisfiesFair_spec : ∀ A φ,
    satisfiesFair A φ ↔
      ∀ run, run ∈ initialPaths → run ∈ fairPaths A → holds run φ

/-- Construct fair initial paths and fair LTL satisfaction for a transition system without
terminal states. Paths are infinite runs and are initial exactly when their first state is
initial. Atoms are interpreted by membership in the state labelling. Unconditional, strong,
and weak constraints have the forms `G F C`, `G F B → G F C`, and `F G B → G F C`, with
propositional `B` and `C`. A fairness assumption is their finite conjunction, evaluated from
the first state. Satisfaction under that assumption quantifies over every fair initial path.

Sources: C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008,
Definitions 5.25–5.26; J.-P. Katoen, *Model Checking*, Lecture 14: Fairness, RWTH Aachen,
2019, slides 12, 14 and 15. -/
@[nolint unusedArguments defsWithUnderscore]
def fair_initial_path_semantics {State Label Atom : Type*}
    (lts : Cslib.LTS State Label) (initial : Set State) (labelling : State → Set Atom)
    (noTerminal : ∀ s, ¬ lts.IsTerminal s) : FairPathSemantics lts initial labelling :=
  let constraint : FairnessConstraint Atom → Formula Atom := fun c =>
    match c with
    | .unconditional C => Formula.always (Formula.eventually C.toLTL)
    | .strong B C =>
      Formula.imp (Formula.always (Formula.eventually B.toLTL))
        (Formula.always (Formula.eventually C.toLTL))
    | .weak B C =>
      Formula.imp (Formula.eventually (Formula.always B.toLTL))
        (Formula.always (Formula.eventually C.toLTL))
  let assumption : List (FairnessConstraint Atom) → Formula Atom := fun A =>
    A.foldr (fun c rest => Formula.and (constraint c) rest) Formula.top
  let valuation : State → Atom → Prop := fun s p => p ∈ labelling s
  { paths := {run | lts.OmegaRun run}
    initialPaths := {run | lts.OmegaRun run ∧ run 0 ∈ initial}
    valuation := valuation
    holds := fun run φ => Satisfies valuation run φ
    constraintFormula := constraint
    assumptionFormula := assumption
    fairPaths := fun A => {run | lts.OmegaRun run ∧ Satisfies valuation run (assumption A)}
    satisfiesFair := fun A φ => ∀ run, (lts.OmegaRun run ∧ run 0 ∈ initial) →
      (lts.OmegaRun run ∧ Satisfies valuation run (assumption A)) → Satisfies valuation run φ
    paths_spec := fun _ => Iff.rfl
    initialPaths_spec := fun _ => Iff.rfl
    valuation_spec := fun _ _ => Iff.rfl
    holds_spec := fun _ _ => Iff.rfl
    unconditional_spec := fun _ => rfl
    strong_spec := fun _ _ => rfl
    weak_spec := fun _ _ => rfl
    assumptionFormula_spec := fun _ => rfl
    fairPaths_spec := fun _ _ => Iff.rfl
    satisfiesFair_spec := fun _ _ => Iff.rfl }

end WantedExt.Logic.FairInitialPathsWanted
