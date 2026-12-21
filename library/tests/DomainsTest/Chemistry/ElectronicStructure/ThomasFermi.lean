/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.ElectronicStructure.ThomasFermi

/-!
# Checks for Thomas–Fermi and Thomas–Fermi–von Weizsäcker energies
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.ElectronicStructure

open MeasureTheory

-- The Thomas–Fermi constant is positive for two spin states and vanishes for none.
example : 0 < thomasFermiConstant 2 := by
  unfold thomasFermiConstant
  positivity

example : thomasFermiConstant 0 = 0 := by
  simp [thomasFermiConstant, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]

-- The zero density is admissible and its functional is the nuclear repulsion.
private theorem isTFDensity_zero : IsTFDensity 0 := by
  refine ⟨fun _ => le_rfl, integrable_zero _ _ _, ?_⟩
  have h : (fun x : PhysicalSpace => (0 : PhysicalSpace → ℝ) x ^ (5 / 3 : ℝ)) = 0 := by
    funext x
    simp [Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)]
  rw [h]
  exact integrable_zero _ _ _

example : IsTFDensity 0 := isTFDensity_zero

private theorem thomasFermiFunctional_zero (q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) :
    thomasFermiFunctional q Z R 0 = nuclearRepulsion Z R := by
  simp [thomasFermiFunctional, directCoulombEnergy, Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)]

example (q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) :
    thomasFermiFunctional q Z R 0 = nuclearRepulsion Z R :=
  thomasFermiFunctional_zero q K Z R

-- When the energies are bounded below, the zero density bounds the energies with no electrons.
example (q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (hb : BddBelow {E : ℝ | ∃ ρ, IsTFDensity ρ ∧ ∫ x, ρ x = 0 ∧
      E = thomasFermiFunctional q Z R ρ}) :
    thomasFermiEnergy q Z R 0 ≤ nuclearRepulsion Z R :=
  csInf_le hb ⟨0, isTFDensity_zero, by simp, (thomasFermiFunctional_zero q K Z R).symm⟩

example (q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) (lam : ℝ) (hlam : 0 ≤ lam)
    (hb : BddBelow {E : ℝ | ∃ ρ, IsTFDensity ρ ∧ ∫ x, ρ x ≤ lam ∧
      E = thomasFermiFunctional q Z R ρ}) :
    relaxedThomasFermiEnergy q Z R lam ≤ nuclearRepulsion Z R :=
  csInf_le hb ⟨0, isTFDensity_zero, by simpa using hlam, (thomasFermiFunctional_zero q K Z R).symm⟩

-- The neutral energies are the energies at the total charge.
example (q : ℕ) (Z : Fin 2 → ℝ) (R : Fin 2 → PhysicalSpace) :
    neutralTFEnergy q Z R = thomasFermiEnergy q Z R (Z 0 + Z 1) := by
  simp [neutralTFEnergy, Fin.sum_univ_two]

example (q : ℕ) (Z : ℝ) :
    atomicTFEnergy q Z = thomasFermiEnergy q (fun _ : Fin 1 => Z) (fun _ => 0) Z := by
  simp [atomicTFEnergy, neutralTFEnergy]

-- The zero amplitude is admissible, and its functional is the nuclear repulsion.
private theorem isTFWAmplitude_zero : IsTFWAmplitude 0 0 := by
  refine ⟨fun _ => le_rfl, ⟨?_, fun _ => ?_, fun φ _ _ a => ?_⟩⟩
  · convert (MemLp.zero : MemLp (0 : PhysicalSpace → ℂ) 2 volume) using 1
  · convert (MemLp.zero : MemLp (0 : PhysicalSpace → ℂ) 2 volume) using 1
  · simp

example : IsTFWAmplitude 0 0 := isTFWAmplitude_zero

private theorem tfwFunctional_zero (q : ℕ) (A : ℝ) (K : ℕ) (Z : Fin K → ℝ)
    (R : Fin K → PhysicalSpace) : tfwFunctional q A Z R 0 0 = nuclearRepulsion Z R := by
  simp [tfwFunctional, directCoulombEnergy, Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)]

example (q : ℕ) (A : ℝ) (K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) :
    tfwFunctional q A Z R 0 0 = nuclearRepulsion Z R :=
  tfwFunctional_zero q A K Z R

-- A minimizer is admissible, and its functional is at most the nuclear repulsion, the
-- functional of the zero amplitude.
example (q : ℕ) (A : ℝ) (K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (u : PhysicalSpace → ℝ) (g : Fin 3 → PhysicalSpace → ℝ) (h : IsTFWMinimizer q A Z R u g) :
    IsTFWAmplitude u g ∧ tfwFunctional q A Z R u g ≤ nuclearRepulsion Z R :=
  ⟨h.1, (h.2 0 0 isTFWAmplitude_zero).trans_eq (tfwFunctional_zero q A K Z R)⟩

-- An amplitude whose functional exceeds the nuclear repulsion is not a minimizer.
example (q : ℕ) (A : ℝ) (K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (u : PhysicalSpace → ℝ) (g : Fin 3 → PhysicalSpace → ℝ)
    (hlt : nuclearRepulsion Z R < tfwFunctional q A Z R u g) :
    ¬ IsTFWMinimizer q A Z R u g := fun h =>
  absurd hlt (not_lt.mpr ((h.2 0 0 isTFWAmplitude_zero).trans_eq (tfwFunctional_zero q A K Z R)))

end Domains.Chemistry.ElectronicStructure
