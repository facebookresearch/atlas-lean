/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.QuantumIsingThermalProduct
import PhyslibExt.CondensedMatter.QuantumIsingSpectrum
import Mathlib.Tactic.NormNum

open scoped BigOperators Matrix.Norms.Operator

namespace PhyslibExtTest.CondensedMatter.QuantumIsingThermalProduct

open PhyslibExt.CondensedMatter.QuantumIsingJordanWigner
open PhyslibExt.CondensedMatter.QuantumIsingFourier
open PhyslibExt.CondensedMatter.QuantumIsingBogoliubov
open PhyslibExt.CondensedMatter.QuantumIsingOccupations
open PhyslibExt.CondensedMatter.QuantumIsingPhysicalParity
open PhyslibExt.CondensedMatter.QuantumIsingVacuumParity
open PhyslibExt.CondensedMatter.QuantumIsingPhysicalSelection
open PhyslibExt.CondensedMatter.QuantumIsingThermalTrace
open PhyslibExt.CondensedMatter.QuantumIsingThermalProduct
open PhyslibExt.CondensedMatter.QuantumIsingSpectrum

-- Direct matrix-exponential evaluation at β = 0, independently of the thermal product.
example (n : ℕ) (J h : ℝ) : spinPartitionFunction n 0 J h = (2 : ℂ) ^ (n + 1) := by
  simp [spinPartitionFunction, spinThermalOperator, Basis]

-- With both Hamiltonian coefficients zero, every temperature counts the original spin states.
example (n : ℕ) (β : ℝ) : spinPartitionFunction n β 0 0 = (2 : ℂ) ^ (n + 1) := by
  simp [spinPartitionFunction, spinThermalOperator, spinHamiltonian, openSpinHamiltonian, Basis]

private lemma bandEnergy_free {N : ℕ} [NeZero N] (odd : Bool) (k : ZMod N) :
    bandEnergy 0 1 odd k = 2 := by
  norm_num [bandEnergy, bandVector]

-- The expected product of N independent single-spin partition functions.
example (n : ℕ) (hn : 1 ≤ n) (β : ℝ) :
    spinPartitionFunction n β 0 1 =
      (2 : ℂ) ^ (n + 1) * (Real.cosh β : ℂ) ^ (n + 1) := by
  have hβ : β * 2 / 2 = β := by ring
  have hC (odd : Bool) : coshProduct (N := n + 1) β 0 1 odd =
      (Real.cosh β : ℂ) ^ (n + 1) := by
    simp [coshProduct, bandEnergy_free, hβ, ZMod.card]
  have hS : sinhProduct (N := n + 1) β 0 1 false =
      sinhProduct (N := n + 1) β 0 1 true := by
    simp [sinhProduct, bandEnergy_free]
  rw [spinPartitionFunction_cosh_sinh n hn]
  simp only [thermalParitySign, vacuumSign_free, Bool.false_eq_true, ite_false,
    ite_true, one_mul, neg_mul, hC, hS]
  have hpow : (2 : ℂ) ^ (n + 1) = (2 : ℂ) ^ n * 2 := pow_succ _ _
  rw [hpow]
  ring

-- Original two-spin spectrum: both directed closing bonds are counted.
example : (spinHamiltonian 1 2 0).charpoly.roots = {-4, 4, -4, 4} := by
  rw [energy_roots]
  have hs : Real.sqrt 4 = 2 := by
    have h := Real.sqrt_sq_eq_abs (2 : ℝ)
    norm_num at h
    exact h
  norm_num [energies, energyRadius, hs]

-- A negative coupling preserves the actual two-spin energy multiset with multiplicities.
example : (spinHamiltonian 1 (-3) 4).charpoly.roots = {-10, 10, 6, -6} := by
  rw [energy_roots]
  have hs : Real.sqrt 25 = 5 := by
    have h := Real.sqrt_sq_eq_abs (5 : ℝ)
    norm_num at h
    exact h
  norm_num [energies, energyRadius, hs]

-- The odd-length antiperiodic fixed mode has translation phase exp(iπ) = −1.
example : modePhase (N := 3) false 1 = (-1 : ℂ) := by
  rw [modePhase, ← antiperiodic_twist_sq, mul_comm, ← pow_succ]
  exact boundaryTwist_pow (N := 3) false

private lemma univ_three : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide

-- The odd-length antiperiodic fixed label is k = 1; a negative free field counts it once.
example : partner false (1 : ZMod 3) = 1 ∧
    negativeFixedCount (N := 3) 0 (-1) false = 1 := by
  classical
  constructor
  · decide
  · unfold negativeFixedCount
    rw [univ_three]
    norm_num [partner, bandVector]
    decide

-- That negative-field canonical vacuum is excluded from even physical spin parity.
example : Module.finrank ℂ (LinearMap.range
    (physicalStateProjector (N := 3) 0 (-1) false (fun _ => false)).toLin') = 0 := by
  classical
  rw [physicalStateProjector_rank_eq]
  norm_num [physicalConfiguration, negativeFixedCount, occupationCount, univ_three,
    partner, bandVector]
  decide

-- A distinct partner pair on the negative real axis contributes no fixed-mode sign.
example : bandVector (N := 4) 0 (-1) true 1 = (-2 : ℂ) ∧
    fixedModeSign (N := 4) 0 (-1) true 1 * fixedModeSign (N := 4) 0 (-1) true 3 = 1 := by
  constructor
  · norm_num [bandVector]
  · rw [fixedModeSign_nonfixed 0 (-1) true 1 (by decide),
      fixedModeSign_nonfixed 0 (-1) true 3 (by decide)]
    norm_num

-- The critical periodic k = 0 mode has zero energy and kills the signed thermal product.
example {N : ℕ} [NeZero N] (β : ℝ) : sinhProduct (N := N) β 1 1 true = 0 := by
  classical
  unfold sinhProduct
  apply Finset.prod_eq_zero (Finset.mem_univ (0 : ZMod N))
  simp [bandEnergy, bandVector, modePhase, boundaryTwist]

-- The odd-length physical subspace has four selected configurations in either sector.
example (J h : ℝ) (odd : Bool) : physicalConfigurationCount (N := 3) J h odd = 4 := by
  simpa using physicalConfigurationCount_eq (N := 3) J h odd

#print axioms thermalParitySign
#print axioms physicalStateProjector_trace_parity_weight
#print axioms physicalStateProjector_rank_parity_weight
#print axioms coshProduct
#print axioms sinhProduct
#print axioms boltzmannExponent_sum
#print axioms boltzmannWeight_product
#print axioms boltzmannSum_cosh
#print axioms signedBoltzmannSum_sinh
#print axioms physicalPartitionSum_cosh_sinh
#print axioms spinPartitionFunction_cosh_sinh

end PhyslibExtTest.CondensedMatter.QuantumIsingThermalProduct
