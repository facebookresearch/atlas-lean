/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.NonEquilibriumPotential

open WantedExt.Biology.NonEquilibriumPotentialWanted MathlibExt.Biology.Dynamics.ComplexBalanced

variable {ρ : Type*} [Fintype ρ] (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ)

/-- Deaths are reflected at and below the lowest state of the class. -/
example (V : ℝ) (i₀ : ℕ) : classDeathRate N κ V i₀ i₀ = 0 := by
  simp [classDeathRate]

/-- Away from the lowest state the class birth rate is the mass-action birth rate. -/
example (V : ℝ) (i₀ i : ℕ) (hi : i ≠ i₀) : classBirthRate N κ V i₀ i = birthRate N κ V i := by
  simp [classBirthRate, hi]

/-- Under the hypotheses of the theorem, every positive volume has a stationary law, and the
deterministic flow does not increase the non-equilibrium potential. -/
example (i₀ : ℕ) (hκ : ∀ r, 0 ≤ κ r)
    (hstep : ∀ r, N.prod r () = N.src r () + 1 ∨ N.src r () = N.prod r () + 1)
    (hbirth : ∃ r, 0 < κ r ∧ N.prod r () = N.src r () + 1)
    (hdeath : ∃ r, 0 < κ r ∧ N.src r () = N.prod r () + 1)
    (hclass : ∀ i, i₀ < i → 0 < birthRate N κ 1 i ∧ 0 < deathRate N κ 1 i)
    (hdominance : (birthPolynomial N κ).natDegree < (deathPolynomial N κ).natDegree) :
    (∃ π : ℕ → ℝ, IsStationary N κ 1 i₀ π) ∧
      ∃ xMax : ℝ, 0 ≤ xMax ∧ ∀ x : ℝ, 0 < x →
        -logRatio N κ x * N.massActionField κ (fun _ => x) () ≤ 0 := by
  obtain ⟨hex, xMax, hx0, -, -, -, hder, -⟩ :=
    stationaryLaw_potential_limit N κ i₀ hκ hstep hbirth hdeath hclass (Or.inl hdominance)
  exact ⟨hex 1 one_pos, xMax, hx0, fun x hx => (hder x hx).2⟩
