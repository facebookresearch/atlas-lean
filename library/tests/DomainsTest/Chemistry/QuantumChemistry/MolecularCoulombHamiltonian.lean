/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.QuantumChemistry.MolecularCoulombHamiltonian
import Mathlib.Tactic.FinCases

/-! # Tests for the molecular Coulomb Hamiltonian -/

noncomputable section

open Domains.Chemistry.QuantumChemistry.MolecularCoulomb Sum

namespace MolecularCoulombTest

-- With one electron, antisymmetry imposes no restriction. Both Laplacians vanish here.
private def constantAmplitude : WaveFunction 1 1 where
  amplitude _ _ := 1
  exchange _ _ i j h := (h (Subsingleton.elim i j)).elim

example (mass : Fin 1 → {m : ℝ // 0 < m}) (q : Positions 1 1) (s : Fin 1 → Fin 2) :
    hamiltonian (fun _ ↦ 1) mass constantAmplitude q s =
      -((1 / dist (q (inl 0)) (q (inr 0)) : ℝ) : ℂ) := by
  simp [hamiltonian, constantAmplitude, potential]

-- The constant amplitude cannot satisfy the zero-energy equation at separated sites.
example (mass : Fin 1 → {m : ℝ // 0 < m}) (q : Positions 1 1) (hq : Function.Injective q) :
    ¬schrodingerEquation (fun _ ↦ 1) mass constantAmplitude 0 := by
  intro h
  have hne : q (inl 0) ≠ q (inr 0) := hq.ne (by simp)
  simpa [hamiltonian, constantAmplitude, potential, hne] using h q hq (fun _ ↦ 0)

-- The two same-species pairs occur once each, alongside the four cross terms.
example (Z : Fin 2 → ℕ+) (q : Positions 2 2) :
    potential Z q =
      -(((Z 0 : ℝ) / dist (q (inl 0)) (q (inr 0)) + Z 1 / dist (q (inl 0)) (q (inr 1))) +
        ((Z 0 : ℝ) / dist (q (inl 1)) (q (inr 0)) + Z 1 / dist (q (inl 1)) (q (inr 1)))) +
      1 / dist (q (inl 0)) (q (inl 1)) +
      (Z 0 : ℝ) * Z 1 / dist (q (inr 0)) (q (inr 1)) := by
  have h₀ : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h₁ : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp only [potential, Fin.sum_univ_two, h₀, h₁, Finset.sum_singleton, Finset.sum_empty, add_zero]

-- A spin-only amplitude can be nonzero even when the two spatial coordinates agree.
private def spinDifference : WaveFunction 2 1 where
  amplitude _ s := ((s 0).val : ℂ) - (s 1).val
  exchange q s i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [Function.comp_apply]

example (q : Positions 2 1) : spinDifference.amplitude q (fun i ↦ i) = -1 := by
  simp [spinDifference]

end MolecularCoulombTest
