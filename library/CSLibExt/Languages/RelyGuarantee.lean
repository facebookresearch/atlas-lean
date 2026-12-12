/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Data.List.Basic
public import Mathlib.Logic.Relation

/-!
# Rely-guarantee commands and their small-step semantics

Commands with state transformers and set-valued guards, sequential and parallel configurations,
the least program transition relation (with atomic await), its finite executions and the
parallel step, after Prensa Nieto's HOL-Hoare_Parallel.
-/

namespace Cslib.Languages.RelyGuarantee

@[expose] public section

universe u

/-- **Rely-guarantee command.** Commands with state transformers and set-valued guards. -/
inductive Command (State : Type*) where
  | basic (f : State → State)
  | seq (first second : Command State)
  | cond (guard : Set State) (yes no : Command State)
  | whileDo (guard : Set State) (body : Command State)
  | await (guard : Set State) (body : Command State)

/-- **Sequential configuration of a rely-guarantee program.** Sequential configurations; `none`
denotes termination. -/
abbrev Config (State : Type*) := Option (Command State) × State

mutual

/-- **Program step of a rely-guarantee command.** The least program transition relation, including
atomic, interference-free await. -/
inductive ProgramStep {State : Type u} : Config State → Config State → Prop where
  | basic (f : State → State) (s : State) :
      ProgramStep (some (.basic f), s) (none, f s)
  | seqDone {first second : Command State} {s t : State} :
      ProgramStep (some first, s) (none, t) →
      ProgramStep (some (.seq first second), s) (some second, t)
  | seqStep {first second residual : Command State} {s t : State} :
      ProgramStep (some first, s) (some residual, t) →
      ProgramStep (some (.seq first second), s) (some (.seq residual second), t)
  | condTrue {guard : Set State} {yes no : Command State} {s : State} :
      s ∈ guard → ProgramStep (some (.cond guard yes no), s) (some yes, s)
  | condFalse {guard : Set State} {yes no : Command State} {s : State} :
      s ∉ guard → ProgramStep (some (.cond guard yes no), s) (some no, s)
  | whileFalse {guard : Set State} {body : Command State} {s : State} :
      s ∉ guard → ProgramStep (some (.whileDo guard body), s) (none, s)
  | whileTrue {guard : Set State} {body : Command State} {s : State} :
      s ∈ guard → ProgramStep (some (.whileDo guard body), s)
        (some (.seq body (.whileDo guard body)), s)
  | await {guard : Set State} {body : Command State} {s t : State} :
      s ∈ guard → ProgramSteps (some body, s) (none, t) →
      ProgramStep (some (.await guard body), s) (none, t)

/-- **Finite program-only executions of a rely-guarantee command.** Program-only finite execution:
finite sequences of program steps. -/
inductive ProgramSteps {State : Type u} : Config State → Config State → Prop where
  | refl (a : Config State) : ProgramSteps a a
  | tail {a b c : Config State} :
      ProgramSteps a b → ProgramStep b c → ProgramSteps a c

end

/-- **Program-only executions are the reflexive-transitive closure of program steps.** The mutual
execution relation is exactly the usual reflexive-transitive closure. -/
theorem programSteps_iff {State : Type*} {a b : Config State} :
    ProgramSteps a b ↔ Relation.ReflTransGen ProgramStep a b := by
  constructor
  · intro h
    refine ProgramSteps.rec (motive_1 := fun _ _ _ => True)
      (motive_2 := fun a b _ => Relation.ReflTransGen ProgramStep a b)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    all_goals try (intros; trivial)
    intro a b c _ step ih _
    exact ih.tail step
  · intro h
    induction h with
    | refl => exact .refl _
    | tail h step ih => exact .tail ih step

/-- **Parallel configuration of rely-guarantee programs.** Parallel configurations share one state
among a list of optional commands. -/
abbrev ParallelConfig (State : Type*) := List (Option (Command State)) × State

/-- **Rely-guarantee parallel step.** One component steps; the prefix and suffix of the command list
are preserved. -/
def parallelStep {State : Type*} (a b : ParallelConfig State) : Prop :=
  ∃ (front back : List (Option (Command State))) (P Q : Option (Command State)),
    a.1 = front ++ P :: back ∧ b.1 = front ++ Q :: back ∧
      ProgramStep (P, a.2) (Q, b.2)


/-- **Trace semantics of a program relation.** The trace semantics of a program relation `step` with
termination test `terminated`: environment steps keep the control and change the state arbitrarily;
computations are nonempty lists whose consecutive configurations are related by `step` or an
environment step; `assum pre R` holds the computations starting in `pre` whose environment steps lie
in `R`; `comm G post` holds those whose `step` transitions lie in `G` and whose final configuration,
if terminated, has its state in `post`; and `satisfies P pre R G post` holds when every computation
from control `P` in `assum pre R` lies in `comm G post`. -/
structure TraceModel (State Control : Type*) (step : (Control × State) → (Control × State) → Prop)
    (terminated : Control → Prop) where
  environmentStep : (Control × State) → (Control × State) → Prop
  computation : Set (List (Control × State))
  assum : Set State → Set (State × State) → Set (List (Control × State))
  comm : Set (State × State) → Set State → Set (List (Control × State))
  satisfies : Control → Set State → Set (State × State) → Set (State × State) → Set State → Prop
  environmentStep_iff : ∀ a b, environmentStep a b ↔ a.1 = b.1
  computation_iff : ∀ trace, trace ∈ computation ↔
    trace ≠ [] ∧ trace.IsChain (fun a b => step a b ∨ environmentStep a b)
  assum_iff : ∀ pre R trace, trace ∈ assum pre R ↔
    trace ∈ computation ∧
      (∀ first, trace.head? = some first → first.2 ∈ pre) ∧
      trace.IsChain (fun a b => environmentStep a b → (a.2, b.2) ∈ R)
  comm_iff : ∀ G post trace, trace ∈ comm G post ↔
    trace ∈ computation ∧
      trace.IsChain (fun a b => step a b → (a.2, b.2) ∈ G) ∧
      (∀ last, trace.getLast? = some last → terminated last.1 → last.2 ∈ post)
  satisfies_iff : ∀ P pre R G post, satisfies P pre R G post ↔
    ∀ s trace, trace.head? = some (P, s) →
      trace ∈ assum pre R → trace ∈ comm G post

/-- **Sequential and parallel rely-guarantee trace models.** The sequential and parallel models,
together with rely-stability of assertions. -/
structure RelyGuaranteeTraceModel (State : Type*) where
  sequential : TraceModel State (Option (Command State)) ProgramStep (fun P => P = none)
  parallel : TraceModel State (List (Option (Command State))) parallelStep
    (fun Ps => ∀ P ∈ Ps, P = none)
  stable : Set State → Set (State × State) → Prop
  stable_iff : ∀ p R, stable p R ↔ ∀ s t, s ∈ p → (s, t) ∈ R → t ∈ p

/-- **Trace model of rely-guarantee reasoning.** Construct the sequential and parallel
trace models for an arbitrary state type. Commands, optional-command configurations and
the least small-step program relation are fixed above; await executes its body to
termination using program transitions only. In each model, environment steps preserve
the command control and may change the state arbitrarily, including after termination.
Computations are finite nonempty configuration lists in which each consecutive pair is a
program step or an environment step. Assumptions require the initial
precondition and the rely relation on every environment transition; commitments require
the guarantee on every program transition and the postcondition at a terminated final
configuration. A control satisfies `(pre, R, G, post)` when every computation that starts at that
control in any initial state and lies in the assumptions also lies in the commitments.
Assertion stability is preservation along the rely relation. Parallel program steps
update one component in a shared state; termination means every component is `none`,
also for an empty component list. Sequential command satisfaction is
`sequential.satisfies (some C)` and parallel command satisfaction is
`parallel.satisfies (components.map some)`.

Source: L. Prensa Nieto, *Hoare Logic for Parallel Programs*, Isabelle/HOL
HOL-Hoare_Parallel library, document of May 23, 2024, §§3.1–3.3 (`etran`, `ctran`,
`cptn`, `assum`, `comm`, `com-validity` and their parallel counterparts), and §3.4.1
(`stable`). See also P. Aczel, *On an inference rule for parallel composition* (1983),
and K. R. Apt, F. S. de Boer and E.-R. Olderog, *Verification of Sequential and
Concurrent Programs*, 3rd ed. (2009). -/
def relyGuaranteeTraceModel (State : Type*) : RelyGuaranteeTraceModel State where
  sequential :=
    { environmentStep := fun a b => a.1 = b.1
      computation := {trace | trace ≠ [] ∧ trace.IsChain (fun a b => ProgramStep a b ∨ a.1 = b.1)}
      assum := fun pre R => {trace |
        (trace ≠ [] ∧ trace.IsChain (fun a b => ProgramStep a b ∨ a.1 = b.1)) ∧
        (∀ first, trace.head? = some first → first.2 ∈ pre) ∧
        trace.IsChain (fun a b => a.1 = b.1 → (a.2, b.2) ∈ R)}
      comm := fun G post => {trace |
        (trace ≠ [] ∧ trace.IsChain (fun a b => ProgramStep a b ∨ a.1 = b.1)) ∧
        trace.IsChain (fun a b => ProgramStep a b → (a.2, b.2) ∈ G) ∧
        (∀ last, trace.getLast? = some last → last.1 = none → last.2 ∈ post)}
      satisfies := fun P pre R G post => ∀ s trace, trace.head? = some (P, s) →
        ((trace ≠ [] ∧ trace.IsChain (fun a b => ProgramStep a b ∨ a.1 = b.1)) ∧
          (∀ first, trace.head? = some first → first.2 ∈ pre) ∧
          trace.IsChain (fun a b => a.1 = b.1 → (a.2, b.2) ∈ R)) →
        ((trace ≠ [] ∧ trace.IsChain (fun a b => ProgramStep a b ∨ a.1 = b.1)) ∧
          trace.IsChain (fun a b => ProgramStep a b → (a.2, b.2) ∈ G) ∧
          (∀ last, trace.getLast? = some last → last.1 = none → last.2 ∈ post))
      environmentStep_iff := fun _ _ => Iff.rfl
      computation_iff := fun _ => Iff.rfl
      assum_iff := fun _ _ _ => Iff.rfl
      comm_iff := fun _ _ _ => Iff.rfl
      satisfies_iff := fun _ _ _ _ _ => Iff.rfl }
  parallel :=
    { environmentStep := fun a b => a.1 = b.1
      computation := {trace | trace ≠ [] ∧ trace.IsChain (fun a b => parallelStep a b ∨ a.1 = b.1)}
      assum := fun pre R => {trace |
        (trace ≠ [] ∧ trace.IsChain (fun a b => parallelStep a b ∨ a.1 = b.1)) ∧
        (∀ first, trace.head? = some first → first.2 ∈ pre) ∧
        trace.IsChain (fun a b => a.1 = b.1 → (a.2, b.2) ∈ R)}
      comm := fun G post => {trace |
        (trace ≠ [] ∧ trace.IsChain (fun a b => parallelStep a b ∨ a.1 = b.1)) ∧
        trace.IsChain (fun a b => parallelStep a b → (a.2, b.2) ∈ G) ∧
        (∀ last, trace.getLast? = some last → (∀ P ∈ last.1, P = none) → last.2 ∈ post)}
      satisfies := fun P pre R G post => ∀ s trace, trace.head? = some (P, s) →
        ((trace ≠ [] ∧ trace.IsChain (fun a b => parallelStep a b ∨ a.1 = b.1)) ∧
          (∀ first, trace.head? = some first → first.2 ∈ pre) ∧
          trace.IsChain (fun a b => a.1 = b.1 → (a.2, b.2) ∈ R)) →
        ((trace ≠ [] ∧ trace.IsChain (fun a b => parallelStep a b ∨ a.1 = b.1)) ∧
          trace.IsChain (fun a b => parallelStep a b → (a.2, b.2) ∈ G) ∧
          (∀ last, trace.getLast? = some last → (∀ P ∈ last.1, P = none) → last.2 ∈ post))
      environmentStep_iff := fun _ _ => Iff.rfl
      computation_iff := fun _ => Iff.rfl
      assum_iff := fun _ _ _ => Iff.rfl
      comm_iff := fun _ _ _ => Iff.rfl
      satisfies_iff := fun _ _ _ _ _ => Iff.rfl }
  stable p R := ∀ s t, s ∈ p → (s, t) ∈ R → t ∈ p
  stable_iff _ _ := Iff.rfl

end

end Cslib.Languages.RelyGuarantee
