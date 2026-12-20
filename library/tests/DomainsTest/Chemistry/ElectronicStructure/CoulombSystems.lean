/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.ElectronicStructure.CoulombSystems

/-!
# Checks for Coulomb systems of electrons and clamped nuclei
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.ElectronicStructure

open MeasureTheory

-- The coordinate directions are the standard unit vectors.
example : coordinateDirection 1 1 = 1 := by simp [coordinateDirection]

example : coordinateDirection 0 1 = 0 := by simp [coordinateDirection]

example : electronCoordinateDirection (N := 2) (0, 1) 0 = coordinateDirection 1 := by
  simp [electronCoordinateDirection]

example : electronCoordinateDirection (N := 2) (0, 1) 1 = 0 := by
  simp [electronCoordinateDirection]

-- The zero function has the zero weak derivatives along any directions.
private theorem hasWeakL2Derivatives_zero {ι : Type*} (e : ι → PhysicalSpace) :
    HasWeakL2Derivatives e (0 : PhysicalSpace → ℂ) 0 :=
  ⟨MemLp.zero, fun _ => by convert (MemLp.zero : MemLp (0 : PhysicalSpace → ℂ) 2 volume) using 1,
    fun φ _ _ i => by simp⟩

example : HasWeakL2Derivatives coordinateDirection (0 : PhysicalSpace → ℂ) 0 :=
  hasWeakL2Derivatives_zero _

-- One nucleus of charge 2 at the origin.
example (x : PhysicalSpace) :
    nuclearPotential (fun _ : Fin 1 => (2 : ℝ)) (fun _ => 0) x = 2 / ‖x‖ := by
  simp [nuclearPotential]

-- One nucleus has no repulsion; two nuclei have one pair.
example (Z : Fin 1 → ℝ) (R : Fin 1 → PhysicalSpace) : nuclearRepulsion Z R = 0 := by
  simp [nuclearRepulsion]

example (Z : Fin 2 → ℝ) (R : Fin 2 → PhysicalSpace) :
    nuclearRepulsion Z R = Z 0 * Z 1 / dist (R 0) (R 1) := by
  simp [nuclearRepulsion, Fin.sum_univ_two]

example (x : Fin 2 → PhysicalSpace) : electronRepulsion x = (dist (x 0) (x 1))⁻¹ := by
  simp [electronRepulsion, Fin.sum_univ_two]

example (g : PhysicalSpace → ℝ) : directCoulombEnergy 0 g = 0 := by
  simp [directCoulombEnergy]

-- The zero wavefunction is antisymmetric but not normalized.
example (q N : ℕ) : IsAntisymmetric (0 : (Fin N → Fin q) → (Fin N → PhysicalSpace) → ℂ) := by
  simp [IsAntisymmetric]

example (q N : ℕ) (G : (Fin N → Fin q) → (Fin N × Fin 3) → (Fin N → PhysicalSpace) → ℂ) :
    ¬ IsAdmissibleState q N 0 G := by
  rintro ⟨-, -, h⟩
  simp at h

-- The zero wavefunction with zero derivatives has energy equal to the added constant.
example (q N : ℕ) (w : PhysicalSpace → ℝ) (U : ℝ) :
    manyBodyEnergy (q := q) (N := N) w U 0 0 = U := by
  simp [manyBodyEnergy]

-- When the energies are bounded below, the ground-state energy is at most each of them.
example (q N : ℕ) (w : PhysicalSpace → ℝ) (U : ℝ)
    (Ψ : (Fin N → Fin q) → (Fin N → PhysicalSpace) → ℂ)
    (G : (Fin N → Fin q) → (Fin N × Fin 3) → (Fin N → PhysicalSpace) → ℂ)
    (hΨ : IsAdmissibleState q N Ψ G)
    (hb : BddBelow {E : ℝ | ∃ Ψ G, IsAdmissibleState q N Ψ G ∧ E = manyBodyEnergy w U Ψ G}) :
    manyBodyGroundStateEnergy q N w U ≤ manyBodyEnergy w U Ψ G :=
  csInf_le hb ⟨Ψ, G, hΨ, rfl⟩

example (q N K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (Ψ : (Fin N → Fin q) → (Fin N → PhysicalSpace) → ℂ)
    (G : (Fin N → Fin q) → (Fin N × Fin 3) → (Fin N → PhysicalSpace) → ℂ)
    (hΨ : IsAdmissibleState q N Ψ G)
    (hb : BddBelow {E : ℝ | ∃ Ψ G, IsAdmissibleState q N Ψ G ∧
      E = manyBodyEnergy (fun x => -nuclearPotential Z R x) (nuclearRepulsion Z R) Ψ G}) :
    clampedNucleiEnergy q N Z R ≤
      manyBodyEnergy (fun x => -nuclearPotential Z R x) (nuclearRepulsion Z R) Ψ G :=
  csInf_le hb ⟨Ψ, G, hΨ, rfl⟩

end Domains.Chemistry.ElectronicStructure
