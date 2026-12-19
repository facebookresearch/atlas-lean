/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.MPC.FiniteHorizon
import Mathlib.Algebra.BigOperators.Fin

/-!
# One-step model predictive control

These formulas express feasibility and cost at horizon one in terms of the first and only input,
the initial state, and its successor, using the model in
`MathlibExt.ControlTheory.MPC.FiniteHorizon`.
-/

public section

namespace ControlTheory.MPC

/-- **One-step feasibility.** A horizon-one plan is feasible exactly when its only input is
admissible, its initial state satisfies the state constraint, and its successor is in the terminal
set. The state constraint itself is not tested on the successor. -/
theorem feasible_one_iff {X U : Type*} (f : X → U → X) (x : X) (Us : Set U)
    (Xs Xf : Set X) (u : Fin 1 → U) :
    Feasible f x Us Xs Xf 1 u ↔ u 0 ∈ Us ∧ x ∈ Xs ∧ f x (u 0) ∈ Xf := by
  constructor
  · intro h
    exact ⟨h.1 0, h.2.1 0 (by decide), h.2.2⟩
  · rintro ⟨hu, hx, hf⟩
    refine ⟨fun i => (Subsingleton.elim i 0).symm ▸ hu, ?_, hf⟩
    intro k hk
    have : k = 0 := by omega
    subst k
    exact hx

/-- **One-step cost.** The cost of a horizon-one plan is the stage cost at the initial state and
its only input, plus the terminal cost at the successor. Feasibility is not required for this
identity. -/
theorem cost_one {X U : Type*} (f : X → U → X) (ℓ : X → U → ℝ) (Vf : X → ℝ)
    (x : X) (u : Fin 1 → U) :
    Cost f ℓ Vf x 1 u = ℓ x (u 0) + Vf (f x (u 0)) := by
  simp [Cost, traj]

end ControlTheory.MPC
