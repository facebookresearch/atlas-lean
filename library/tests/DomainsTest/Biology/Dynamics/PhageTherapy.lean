/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.PhageTherapy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for positive invariance in the phage therapy model

A concrete parameter set satisfies `Params.IsValid`. The zero state is an equilibrium of the
zero control, and the constant zero function is an integral solution that stays in
`omegaSet`. A client applies the theorem: along any solution that starts in `omegaSet`, the
total bacterial density stays at most `kCD` and both phage densities stay at most
`phageBound`.
-/

open MeasureTheory Set
open WantedExt.Biology.PhageTherapyWanted

namespace DomainsTest.Biology.Dynamics.PhageTherapy

/-- All rates `1`, except the mutation probability `1/2`. -/
noncomputable def p₀ : Params :=
  ⟨1, 1, 1 / 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

-- The parameter set satisfies the sign conditions.
example : p₀.IsValid := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [p₀]

-- With these parameters `kCD = 1` and `phageBound = (1 + 1 * 1 * 1) / 1 = 2`.
example : p₀.kCD = 1 ∧ p₀.phageBound = 2 := by
  norm_num [p₀, Params.kCD, Params.phageBound, Params.q, Params.psi]

-- The zero state is an equilibrium of the zero control.
example (p : Params) : p.field 0 0 = 0 := by
  ext i
  fin_cases i <;> simp [Params.field, Params.infectionRate]

-- The constant zero function is an integral solution with the zero control.
example (p : Params) (T : ℝ) : p.IsSolution (fun _ => 0) (fun _ => 0) T := by
  have h : p.field 0 0 = 0 := by
    ext i
    fin_cases i <;> simp [Params.field, Params.infectionRate]
  refine ⟨?_, fun t _ => ?_⟩ <;> simp [h]

-- The zero state lies in `omegaSet` for valid parameters.
example : (0 : State) ∈ p₀.omegaSet := by
  refine ⟨fun i => le_rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [p₀, Params.kCD, Params.phageBound, Params.q, Params.psi]

-- A client: along a solution that starts in `omegaSet`, the total bacterial density stays at
-- most `kCD` and the phage densities stay at most `phageBound`.
example (p : Params) (hp : p.IsValid) (u : ℝ → Control)
    (hu : AEMeasurable u (volume.restrict (Ici 0)))
    (hU : ∀ᵐ t ∂(volume.restrict (Ici 0)), u t ∈ U) (T : ℝ) (hT : 0 ≤ T) (x : ℝ → State)
    (hx : p.IsSolution u x T) (hx₀ : x 0 ∈ p.omegaSet) (t : ℝ) (ht : t ∈ Icc 0 T) :
    x t 0 + x t 1 ≤ p.kCD ∧ x t 2 ≤ p.phageBound ∧ x t 4 ≤ p.phageBound := by
  obtain ⟨-, h1, h2, -, h4⟩ := omegaSet_posInvariant p hp u hu hU T hT x hx hx₀ t ht
  exact ⟨h1, h2, h4⟩

end DomainsTest.Biology.Dynamics.PhageTherapy
