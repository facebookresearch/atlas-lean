/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Automata.DA.ToNA

/-!
# Input-driven discrete-time systems

An input-driven update `X × U → X` is the uncurried transition of a `Cslib.FLTS X U`.
For nondeterministic updates, `Cslib.LTS.image` gives the set of possible successors,
and `Cslib.LTS.OmegaExecution` requires each step to take a successor for its current input.
This module uses these same systems for trajectories from a supplied initial state,
optional observations and autonomous updates. No structure is required on the carrier types.

The functional and set-valued presentations use distinct CSLib types, and observations
are separate from the transition data. `discreteTimeSystem_spec` characterizes their
trajectories and observations together without introducing another system type.

## References

- [S. M. LaValle, *Planning Algorithms* (§1.5 background, §2.1, §10.1 and
  §11.1.1)][lavalle2006planning].
-/

public section

namespace ControlTheory

variable {X U Y : Type*}

private def withStart (S : Cslib.FLTS X U) (x₀ : X) : Cslib.Automata.DA X U :=
  { S with start := x₀ }

/-- The infinite run of `S` started at `x₀`, consuming one input at each step. -/
def trajectory (S : Cslib.FLTS X U) (x₀ : X) (input : ℕ → U) : ℕ → X :=
  (withStart S x₀).run input

@[simp] theorem trajectory_zero (S : Cslib.FLTS X U) (x₀ : X) (input : ℕ → U) :
    trajectory S x₀ input 0 = x₀ := by
  rfl

/-- The successor state uses the input at the current time. -/
theorem trajectory_succ (S : Cslib.FLTS X U) (x₀ : X) (input : ℕ → U) (n : ℕ) :
    trajectory S x₀ input (n + 1) = S.tr (trajectory S x₀ input n) (input n) := by
  rfl

/-- For a fixed input stream, `x` starts at `x₀` and follows `S.toLTS` on that stream
if and only if `x = trajectory S x₀ input`. -/
theorem trajectory_iff (S : Cslib.FLTS X U) (x₀ : X) (input : ℕ → U) (x : ℕ → X) :
    (x 0 = x₀ ∧ S.toLTS.OmegaExecution x input) ↔ x = trajectory S x₀ input := by
  let a := withStart S x₀
  have h : a.toNA.Run input x ↔ x 0 = x₀ ∧ S.toLTS.OmegaExecution x input :=
    ⟨fun run ↦ ⟨Set.mem_singleton_iff.mp run.start, run.trans⟩,
      fun run ↦ ⟨Set.mem_singleton_iff.mpr run.1, run.2⟩⟩
  constructor
  · intro hx
    have hr : a.run input = (⟨x⟩ : Cslib.ωSequence X) :=
      (Cslib.Automata.DA.toNA_run (a := a)).mp (h.mpr hx)
    exact (congrArg Cslib.ωSequence.get hr).symm
  · rintro rfl
    apply h.mp
    exact (Cslib.Automata.DA.toNA_run (a := a)).mpr rfl

/-- The initial value and update recurrence uniquely determine the state stream. -/
theorem eq_trajectory_of_recurrence (S : Cslib.FLTS X U) (x₀ : X) (input : ℕ → U)
    {x : ℕ → X} (h₀ : x 0 = x₀) (hstep : ∀ n, x (n + 1) = S.tr (x n) (input n)) :
    x = trajectory S x₀ input :=
  (trajectory_iff S x₀ input x).mp ⟨h₀, fun n ↦ Cslib.FLTS.toLTS_tr.mpr (hstep n).symm⟩

/-- Observations apply the separately supplied output map to the state stream. -/
def observations (S : Cslib.FLTS X U) (observe : X → Y) (x₀ : X) (input : ℕ → U) : ℕ → Y :=
  observe ∘ trajectory S x₀ input

theorem observations_apply (S : Cslib.FLTS X U) (observe : X → Y) (x₀ : X) (input : ℕ → U)
    (n : ℕ) : observations S observe x₀ input n = observe (trajectory S x₀ input n) := by
  rfl

/-- An autonomous system has a single possible input and applies `step` at each transition. -/
def autonomous (step : X → X) : Cslib.FLTS X Unit :=
  ⟨fun x _ ↦ step x⟩

@[simp] theorem autonomous_tr (step : X → X) (x : X) (input : Unit) :
    (autonomous step).tr x input = step x := by
  rfl

/-- A discrete-time system on arbitrary types `X` and `U` is given by an update
`X × U → X`. From `x₀` on the given input stream, its trajectory is exactly the stream
that starts at `x₀` and applies the update with the current input at each step.
With the singleton input type `Unit`, the autonomous trajectory iterates its state map.
For a set-valued update `post`, the labelled successor set is exactly `post (s, u)`,
and a trajectory from `x₀` chooses a member at each step. The observation map is
optional: when provided, it is applied to each current state, including the initial one.

Derived here from the existing CSLib transitions and trajectory API. The Lean statement
uses a common input type and imposes no finiteness, metric, measure, or algebraic structure.

Source: [S. M. LaValle, *Planning Algorithms*
(§1.5 background, §2.1 (2.1), §10.1 p. 499, and §11.1.1 p. 561)][lavalle2006planning]. -/
theorem discreteTimeSystem_spec (update : X × U → X) (post : X × U → Set X)
    (x₀ : X) (input : ℕ → U) (x : ℕ → X) :
    let S : Cslib.FLTS X U := ⟨Function.curry update⟩
    let R : Cslib.LTS X U := ⟨fun s u t ↦ t ∈ post (s, u)⟩
    ((x 0 = x₀ ∧ ∀ k, x (k + 1) = update (x k, input k)) ↔ x = trajectory S x₀ input) ∧
    (∀ (step : X → X) (unitInput : ℕ → Unit) (k : ℕ),
      trajectory (autonomous step) x₀ unitInput k = step^[k] x₀) ∧
    (∀ s u, R.image s u = post (s, u)) ∧
    ((x 0 = x₀ ∧ R.OmegaExecution x input) ↔
      x 0 = x₀ ∧ ∀ k, x (k + 1) ∈ post (x k, input k)) ∧
    (∀ observe : X → Y,
      observations S observe x₀ input = observe ∘ trajectory S x₀ input ∧
      ∀ y : ℕ → Y, (∀ k, y k = observe (x k)) ↔ y = observe ∘ x) := by
  dsimp only
  refine ⟨⟨fun h ↦ eq_trajectory_of_recurrence _ _ _ h.1 h.2, ?_⟩, ?_, ?_, Iff.rfl, ?_⟩
  · rintro rfl
    exact ⟨trajectory_zero _ _ _, trajectory_succ _ _ _⟩
  · intro step unitInput k
    induction k with
    | zero => rfl
    | succ k ih => rw [trajectory_succ, autonomous_tr, ih, Function.iterate_succ_apply']
  · intro s u
    rfl
  · intro observe
    exact ⟨rfl, fun y ↦ funext_iff.symm⟩

end ControlTheory
