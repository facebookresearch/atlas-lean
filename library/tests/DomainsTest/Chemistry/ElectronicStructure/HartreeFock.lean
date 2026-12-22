/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.ElectronicStructure.HartreeFock

/-!
# Checks for Hartree–Fock energies
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.ElectronicStructure

open MeasureTheory
open scoped ComplexConjugate

-- With no orbitals, every tuple is admissible, the density and kernel vanish, and the
-- functional and the energy are the nuclear repulsion.
private theorem isOrthonormalOrbitals_zero (q : ℕ) (φ : Fin 0 → Fin q → PhysicalSpace → ℂ)
    (G : Fin 0 → Fin q → Fin 3 → PhysicalSpace → ℂ) : IsOrthonormalOrbitals q 0 φ G :=
  ⟨fun i => i.elim0, fun i => i.elim0⟩

example (q : ℕ) (φ : Fin 0 → Fin q → PhysicalSpace → ℂ)
    (G : Fin 0 → Fin q → Fin 3 → PhysicalSpace → ℂ) :
    IsOrthonormalOrbitals q 0 φ G :=
  isOrthonormalOrbitals_zero q φ G

example (q : ℕ) (φ : Fin 0 → Fin q → PhysicalSpace → ℂ) (x : PhysicalSpace) :
    orbitalDensity φ x = 0 := by
  simp [orbitalDensity]

example (φ : Fin 1 → Fin 1 → PhysicalSpace → ℂ) (x : PhysicalSpace) :
    orbitalDensity φ x = ‖φ 0 0 x‖ ^ 2 := by
  simp [orbitalDensity]

example (q : ℕ) (φ : Fin 0 → Fin q → PhysicalSpace → ℂ) (x y : PhysicalSpace) (s s' : Fin q) :
    orbitalKernel φ x y s s' = 0 := by
  simp [orbitalKernel]

private theorem hartreeFockFunctional_zero (q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (φ : Fin 0 → Fin q → PhysicalSpace → ℂ) (G : Fin 0 → Fin q → Fin 3 → PhysicalSpace → ℂ) :
    hartreeFockFunctional Z R φ G = nuclearRepulsion Z R := by
  simp [hartreeFockFunctional, orbitalDensity, orbitalKernel]

private theorem hartreeFockEnergy_zero (q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) :
    hartreeFockEnergy q 0 Z R = nuclearRepulsion Z R := by
  have hset : {E : ℝ | ∃ φ G, IsOrthonormalOrbitals q 0 φ G ∧
      E = hartreeFockFunctional Z R φ G} = {nuclearRepulsion Z R} := by
    ext E
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨φ, G, -, rfl⟩
      exact hartreeFockFunctional_zero q K Z R φ G
    · rintro rfl
      exact ⟨fun i => i.elim0, fun i => i.elim0, isOrthonormalOrbitals_zero q _ _,
        (hartreeFockFunctional_zero q K Z R _ _).symm⟩
  rw [hartreeFockEnergy, hset, csInf_singleton]

example (q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) :
    hartreeFockEnergy q 0 Z R = nuclearRepulsion Z R :=
  hartreeFockEnergy_zero q K Z R

example (q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (φ : Fin 0 → Fin q → PhysicalSpace → ℂ)
    (G : Fin 0 → Fin q → Fin 3 → PhysicalSpace → ℂ) : IsHartreeFockMinimizer q 0 Z R φ G :=
  ⟨isOrthonormalOrbitals_zero q φ G, by
    rw [hartreeFockFunctional_zero, hartreeFockEnergy_zero]⟩

-- The Fock form vanishes on the zero test spinor and on the zero spinor.
example (q N K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (φ : Fin N → Fin q → PhysicalSpace → ℂ)
    (χ : Fin q → PhysicalSpace → ℂ) (Gχ : Fin q → Fin 3 → PhysicalSpace → ℂ) :
    fockForm Z R φ 0 χ Gχ = 0 := by
  simp [fockForm, fderiv_zero]

example (q N K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (φ : Fin N → Fin q → PhysicalSpace → ℂ)
    (ψ : Fin q → PhysicalSpace → ℂ) : fockForm Z R φ ψ 0 0 = 0 := by
  simp [fockForm]

-- Zero weights do not give a density matrix of trace 1.
example (q : ℕ) (f : ℕ → Fin q → PhysicalSpace → ℂ) (G : ℕ → Fin q → Fin 3 → PhysicalSpace → ℂ) :
    ¬ IsAdmissibleDensityMatrix q 1 0 f G := by
  rintro ⟨-, -, -, h, -⟩
  have := hasSum_zero.unique h
  norm_num at this

example (q : ℕ) (f : ℕ → Fin q → PhysicalSpace → ℂ) (x : PhysicalSpace) :
    densityMatrixDensity 0 f x = 0 := by
  simp [densityMatrixDensity]

example (q : ℕ) (f : ℕ → Fin q → PhysicalSpace → ℂ) (x y : PhysicalSpace) (s s' : Fin q) :
    densityMatrixKernel 0 f x y s s' = 0 := by
  simp [densityMatrixKernel]

example (q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) (f : ℕ → Fin q → PhysicalSpace → ℂ)
    (G : ℕ → Fin q → Fin 3 → PhysicalSpace → ℂ) :
    extendedHartreeFockFunctional Z R 0 f G = nuclearRepulsion Z R := by
  simp [extendedHartreeFockFunctional, densityMatrixDensity, densityMatrixKernel]

-- When the energies are bounded below, the infimum is at most each of them.
example (q N K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) (w : ℕ → ℝ)
    (f : ℕ → Fin q → PhysicalSpace → ℂ) (G : ℕ → Fin q → Fin 3 → PhysicalSpace → ℂ)
    (h : IsAdmissibleDensityMatrix q N w f G)
    (hb : BddBelow {E : ℝ | ∃ w f G, IsAdmissibleDensityMatrix q N w f G ∧
      E = extendedHartreeFockFunctional Z R w f G}) :
    extendedHartreeFockEnergy q N Z R ≤ extendedHartreeFockFunctional Z R w f G :=
  csInf_le hb ⟨w, f, G, h, rfl⟩

end Domains.Chemistry.ElectronicStructure
