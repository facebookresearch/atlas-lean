/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.WSTS
public import CSLibExt.Foundations.Semantics.LTS.OmegaRun
public import CSLibExt.Computability.Decidability.Basic
public import Cslib.Foundations.Semantics.LTS.Simulation
public import Mathlib.Order.WellFoundedSet
import Cslib.Foundations.Semantics.LTS.Relation

/-!
# Branch-well-structured transition systems

We keep labels when replaying a finite word and erase them for successor sets
and coverability. The order condition concerns the states visited on each run
from the initial state separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.BranchOrder

/-- An ordered labelled transition system has a preorder on its states and a
designated initial state. `LTS.MTr` records a finite run with its label word,
including the empty run. `LTS.CanReach` quantifies over those words. -/
structure System (X A : Type*) [Preorder X] where
  /-- The transitions on states of type `X` with labels of type `A`. -/
  lts : LTS X A
  /-- The initial state. -/
  initial : X

variable {X A : Type*} [Preorder X] (S : System X A)

/-- On each infinite run from the initial state the visited set is finite or
well-quasi-ordered by the state preorder restricted to that set. A finite execution
already visits a finite list of states. -/
def BranchWqo : Prop :=
  ∀ run : ℕ → X, run 0 = S.initial → S.lts.OmegaRun run →
    (Set.range run).Finite ∨ (Set.range run).IsPWO

/-- Whenever a finite word takes a state to a larger or equal state, the same
word can be run again from the endpoint to a state at least as large. This includes
every source, even one unreachable from the initial state. -/
def BranchMonotone : Prop :=
  ∀ x y w, S.lts.MTr x w y → x ≤ y → ∃ z, S.lts.MTr y w z ∧ y ≤ z

/-- **Branch-well-structured transition systems.** Every state has finitely many
successor states. Every finite run from $x$ to $y$ with $x ≤ y$ admits replay of
its exact word from $y$ to some $z ≥ y$. The states visited on each run from the
initial state form a finite or well-quasi-ordered set.

Source: [B. Bollig, A. Finkel and A. Suresh, *Branch-well-structured transition systems
and extensions* (Logical Methods in Computer Science 20(2), paper 12, 2024,
arXiv:2211.15913v4, Definitions 2.5, 3.1, 3.5, 3.8, 3.12 and 5.8, Proposition 3.16
and Theorem 5.2)][bollig2024branch] (not read; unverified). -/
def IsBranchWSTS : Prop :=
  WSTS.FinitelyBranching S.lts.UnlabelledTr ∧ BranchMonotone S ∧ BranchWqo S

/-- Strong monotony means that the preorder is a simulation. A larger or equal
source can match each step with the same label and a larger or equal target. -/
def StronglyMonotone : Prop := S.lts.IsHomSimulation (· ≤ ·)

/-- Strong monotony is equivalent to `WSTS.StronglyCompatible` for every
single-label transition relation separately. -/
theorem stronglyMonotone_iff :
    StronglyMonotone S ↔ ∀ a, WSTS.StronglyCompatible (fun x y => S.lts.Tr x a y) :=
  ⟨fun h a _ _ _ hxy hx => h hxy a _ hx, fun h _ _ hxy a _ hx => h a hxy hx⟩

/-- Strong monotony implies branch monotony by `LTS.IsSimulation.sim_trace` with
the endpoint of the given run as the new source. -/
theorem replay (h : StronglyMonotone S) : BranchMonotone S :=
  fun _ y w run hxy => LTS.IsSimulation.sim_trace h hxy w y run

/-- From an arbitrary source a target is coverable if some finite run ends at
a state above or equal to the target. -/
def CanCover (s t : X) : Prop := ∃ u, S.lts.CanReach s u ∧ t ≤ u

/-- Coverability agrees with `WSTS.CanCover` after forgetting labels, by
`LTS.reflTransGen_unlabelledTr_iff`. -/
theorem bridge (s t : X) :
    CanCover S s t ↔ WSTS.CanCover S.lts.UnlabelledTr s t := by
  simp only [CanCover, WSTS.CanCover, LTS.reflTransGen_unlabelledTr_iff]

/-- Initial coverability fixes the source at the designated initial state. -/
def InitiallyCoverable (t : X) : Prop := CanCover S S.initial t

/-- Boundedness means that only finitely many states can be reached from the
initial state. Runs may have arbitrarily large lengths. -/
def IsBounded : Prop := {u | S.lts.CanReach S.initial u}.Finite

/-- For the given primitive recursive encodings, the state comparison and the
labelled transition predicate are decidable by multi-stack machines, and a computable
function lists exactly the successor states of each state. Repetitions are immaterial. -/
def BranchEffective [Primcodable X] [Primcodable A] : Prop :=
  Decidability.TM2Decidable (fun p : X × X => p.1 ≤ p.2) ∧
  Decidability.TM2Decidable (fun p : X × A × X => S.lts.Tr p.1 p.2.1 p.2.2) ∧
  ∃ next : X → List X, Computable next ∧ ∀ x y, y ∈ next x ↔ S.lts.UnlabelledTr x y

/-- Branch-effectiveness gives finite successor sets by `List.finite_toSet`
on the computed lists. -/
theorem finitelyBranching_of_effective [Primcodable X] [Primcodable A]
    (h : BranchEffective S) : WSTS.FinitelyBranching S.lts.UnlabelledTr := by
  obtain ⟨_, _, next, _, hnext⟩ := h
  intro x
  exact (next x).finite_toSet.subset fun y hy => (hnext x y).mpr hy

end Cslib.BranchOrder
