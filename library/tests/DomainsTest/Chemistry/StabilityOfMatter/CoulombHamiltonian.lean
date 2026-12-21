/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Checks of the Coulomb Hamiltonian definitions

Concrete values of the distance, the coordinate directions, the Coulomb energy and the nuclear
repulsion; the Euclidean distance agrees with the distance of Euclidean three-space; constants
have zero Laplacian; the zero wavefunction is an admissible test function for every statistics,
has zero norm and energy, and lies with zero in the closure of every graph through zero; an
antisymmetric two-particle function; and degenerate cases of the spectral definitions and of the
ground state energies.
-/

namespace Domains.Chemistry.StabilityOfMatter

open MeasureTheory Filter Topology

example : euclidDist3 ![3, 4, 0] ![0, 0, 0] = 5 := by
  rw [euclidDist3, Fin.sum_univ_three]
  norm_num
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

example (u v : Fin 3 → ℝ) :
    euclidDist3 u v = dist (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 v) := by
  simp [euclidDist3, EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

example (u : Fin 3 → ℝ) : euclidDist3 u u = 0 := by
  simp [euclidDist3]

example : ParticlePositions 2 = (Fin 2 → Fin 3 → ℝ) := rfl

example : SpinLabels 2 3 = (Fin 2 → Fin 3) := rfl

example : SpinWaveFn 1 2 = (SpinLabels 1 2 → ParticlePositions 1 → ℂ) := rfl

example : WaveSpace 1 2 = Lp ℂ 2 (configMeasure 1 2) := rfl

example (s : Set (SpinLabels 1 1)) (t : Set (ParticlePositions 1)) :
    configMeasure 1 1 (s ×ˢ t) = Measure.count s * volume t := by
  simp [configMeasure, Measure.prod_prod]

example (φ : SpinWaveFn 1 1) (σ : SpinLabels 1 1) (x : ParticlePositions 1) :
    onConfig φ (σ, x) = φ σ x := rfl

example : coordDir (n := 2) 1 2 1 2 = 1 := by
  simp [coordDir]

example : coordDir (n := 2) 1 2 0 2 = 0 := by
  simp [coordDir]

example (c : ℂ) (v x : ParticlePositions 2) : secondDirDeriv (fun _ => c) v x = 0 := by
  simp [secondDirDeriv]

example (c : ℂ) (i : Fin 2) (x : ParticlePositions 2) : laplacianAt i (fun _ => c) x = 0 := by
  simp [laplacianAt, secondDirDeriv]

example (c : ℂ) : fullLaplacian (n := 2) (q := 1) (fun _ _ => c) = fun _ _ => 0 := by
  funext σ x
  simp [fullLaplacian, laplacianAt, secondDirDeriv]

/-- One electron at distance two from a unit nuclear charge has Coulomb energy minus one half. -/
example : coulombPotential (n := 1) (K := 1) (fun _ => -1) (fun _ => 1) (fun _ => ![0, 0, 0]) 0
    (fun _ => ![2, 0, 0]) = -1 / 2 := by
  simp [coulombPotential, euclidDist3, Fin.sum_univ_three]

example (U : ℝ) (y : ParticlePositions 0) :
    coulombPotential (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin 0 => (0 : ℝ)) Fin.elim0 U y = U := by
  simp [coulombPotential]

/-- Two unit charges at distance two repel with energy one half. -/
example : nuclearRepulsion (fun _ : Fin 2 => (1 : ℝ)) ![![0, 0, 0], ![2, 0, 0]] = 1 / 2 := by
  simp [nuclearRepulsion, Fin.sum_univ_two, euclidDist3, Fin.sum_univ_three]

example (m e : Fin 2 → ℝ) :
    coulombAction (q := 1) m e (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 0 (fun _ _ => 0) =
      fun _ _ => 0 := by
  funext σ x
  simp [coulombAction, laplacianAt, secondDirDeriv]

example (c : ℂ) (U : ℝ) :
    coulombAction (n := 1) (q := 1) (fun _ => 1) (fun _ => 0) (Fin.elim0 : Fin 0 → ℝ) Fin.elim0
      U (fun _ _ => c) = fun _ _ => (U : ℂ) * c := by
  funext σ x
  simp [coulombAction, laplacianAt, secondDirDeriv, coulombPotential]

example (M Z : Fin 1 → ℝ) (φ : SpinWaveFn (1 + 1) 1) :
    moleculeAction 1 1 M Z φ = coulombAction (Fin.append (fun _ => 1) M)
      (Fin.append (fun _ => -1) Z) (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 0 φ := rfl

example (Z : Fin 1 → ℝ) (R : Fin 1 → Fin 3 → ℝ) (φ : SpinWaveFn 1 1) :
    electronicAction Z R φ =
      coulombAction (fun _ => 1) (fun _ => -1) Z R (nuclearRepulsion Z R) φ := rfl

example : IsSmoothCompactWave (fun _ _ => 0 : SpinWaveFn 2 1) :=
  fun _ => ⟨contDiff_const, HasCompactSupport.zero⟩

/-- The function $x_1 - x_2$ of the first coordinates is antisymmetric. -/
example : IsExchangeSymmetric (fun _ : Fin 2 => ()) (fun _ => true)
    (fun (_ : SpinLabels 2 1) (x : ParticlePositions 2) => ((x 0 0 - x 1 0 : ℝ) : ℂ)) := by
  intro i j hij _ σ x
  fin_cases i <;> fin_cases j <;> simp_all [Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- The same function is not symmetric. -/
example : ¬ IsExchangeSymmetric (fun _ : Fin 2 => ()) (fun _ => false)
    (fun (_ : SpinLabels 2 1) (x : ParticlePositions 2) => ((x 0 0 - x 1 0 : ℝ) : ℂ)) := by
  intro h
  have := h 0 1 (by decide) rfl (fun _ => 0) (fun i _ => if i = 0 then 1 else 0)
  simp [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
  norm_num at this

example : ParticleStatistics.bosonic ≠ ParticleStatistics.fermionic := by
  intro h
  cases h

example (φ : SpinWaveFn 2 1) : ParticleStatistics.distinguishable.SymmetryCondition φ := trivial

example (stat : ParticleStatistics) :
    electronicAdmissible stat (fun _ _ => 0 : SpinWaveFn 2 1) := by
  refine ⟨fun _ => ⟨contDiff_const, HasCompactSupport.zero⟩, ?_⟩
  cases stat <;> simp [ParticleStatistics.SymmetryCondition, IsExchangeSymmetric]

example (adm : SpinWaveFn 1 1 → Prop) (act : SpinWaveFn 1 1 → SpinWaveFn 1 1)
    (h0 : adm (fun _ _ => 0)) (ha : act (fun _ _ => 0) = fun _ _ => 0) :
    InClosureGraph adm act 0 0 := by
  have hae : (fun p => onConfig (fun _ _ => (0 : ℂ) : SpinWaveFn 1 1) p -
      (0 : WaveSpace 1 1) p) =ᵐ[configMeasure 1 1] 0 := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (configMeasure 1 1)] with p hp
    rw [hp]
    simp [onConfig]
  have hz : eLpNorm (fun p => onConfig (fun _ _ => (0 : ℂ) : SpinWaveFn 1 1) p -
      (0 : WaveSpace 1 1) p) 2 (configMeasure 1 1) = 0 := by
    rw [eLpNorm_congr_ae hae]
    simp
  refine ⟨fun _ => fun _ _ => 0, fun _ => h0, (tendsto_congr fun _ => hz).2 tendsto_const_nhds,
    ?_⟩
  simp only [ha]
  exact (tendsto_congr fun _ => hz).2 tendsto_const_nhds

example (adm : SpinWaveFn 1 1 → Prop) (act : SpinWaveFn 1 1 → SpinWaveFn 1 1) (E : ℝ) :
    ¬ IsEigenpair adm act 0 E :=
  fun h => h.1 rfl

example (act : SpinWaveFn 1 1 → SpinWaveFn 1 1) (E : ℝ) :
    ¬ InSpectrum (fun _ => False) act E :=
  fun ⟨_, h, _⟩ => h 0

example (act : SpinWaveFn 1 1 → SpinWaveFn 1 1) (E : ℝ) :
    ¬ InEssentialSpectrum (fun _ => False) act E :=
  fun ⟨_, h, _⟩ => h 0

example : waveNormSq (fun _ _ => 0 : SpinWaveFn 1 1) = 0 := by
  simp [waveNormSq, onConfig]

example (act : SpinWaveFn 1 1 → SpinWaveFn 1 1) :
    energyExpectation act (fun _ _ => 0 : SpinWaveFn 1 1) = 0 := by
  simp [energyExpectation, onConfig]

/-- With no admissible wavefunction there is no ground state energy. -/
example (act : SpinWaveFn 1 1 → SpinWaveFn 1 1) (E : ℝ) :
    ¬ IsGroundStateEnergy (fun _ => False) act E := by
  intro h
  have h1 : E + 1 ∈ lowerBounds
      {e : ℝ | ∃ φ, (fun _ => False) φ ∧ waveNormSq φ = 1 ∧ energyExpectation act φ = e} := by
    rintro e ⟨φ, hφ, -⟩
    exact hφ.elim
  linarith [h.2 h1]

example (stat : ParticleStatistics) (Z : Fin 2 → ℝ) (R : Fin 2 → Fin 3 → ℝ) :
    IsElectronicGroundEnergy stat 0 1 Z R (nuclearRepulsion Z R) := by
  simp [IsElectronicGroundEnergy]

example (stat : ParticleStatistics) (Z : Fin 2 → ℝ) (R : Fin 2 → Fin 3 → ℝ) (E : ℝ) :
    IsElectronicGroundEnergy stat 1 1 Z R E ↔
      IsGroundStateEnergy (electronicAdmissible (n := 1) (q := 1) stat)
        (electronicAction Z R) E := by
  simp [IsElectronicGroundEnergy]

end Domains.Chemistry.StabilityOfMatter
