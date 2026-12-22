/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.LotkaVolterraReplicator
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Tests for the partial-change theorem for Lotka–Volterra replicators

* Constant fitnesses `1` and `2`, with the densities `e^s` and `e^{2s}`: at time `0` the
  frequencies are `1/2` and `1/2`, the environmental term vanishes, and the mean fitness `3/2`
  grows at the rate of the variance in fitness, `1/4`.
* A frequency-dependent fitness: type `0` has the fitness `p_1`, the frequency of type `1`, and
  type `1` has fitness `0`. At time `0`, with both densities `1` and their Lotka–Volterra
  velocities `1/2` and `0`, the variance in fitness is `1/16`, but the environmental term is
  `-1/16`, so the mean fitness is stationary: its derivative `0` is not the variance. The
  derivatives at time `0` depend only on the densities and their velocities there, which the curve
  `(1 + s/2, 1)` has.
* One type: the variance in fitness is `0`, whatever the fitness.
-/

namespace DomainsTest.Biology.PopulationGenetics.LotkaVolterraReplicator

open Domains.Biology.PopulationGenetics.LotkaVolterraReplicator
open Domains.Biology.PopulationGenetics.FitnessClassDynamics (frequency)
open MathlibExt.Biology.PopulationGenetics.Selection (meanFitness fitnessVariance)

noncomputable section

/-! ### Constant fitnesses -/

-- The fitnesses `1` and `2`.
def c : Fin 2 → ℝ := ![1, 2]

-- Exponential growth at the rates `c`.
def Pc : ℝ → Fin 2 → ℝ := fun s k => Real.exp (c k * s)

theorem hasDerivAt_Pc (k : Fin 2) : HasDerivAt (fun s => Pc s k) (c k * Pc 0 k) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul (c k)).exp
  simp only [id, mul_one, mul_zero, Real.exp_zero] at h
  simpa [Pc] using h

-- With no environmental term, the mean fitness grows at the rate `Var(c) = 1/4`.
example : HasDerivAt (fun s => meanFitness (frequency (Pc s)) c) (1 / 4) 0 := by
  obtain ⟨-, -, -, hmean⟩ := lotkaVolterra_replicator_partial_change (fun _ => c) Pc 0
    (fun k => Real.exp_pos _) hasDerivAt_Pc
  have h := (hmean 0 fun k => hasDerivAt_const 0 (c k)).1
  convert h using 1
  simp [fitnessVariance, meanFitness, frequency, Pc, c, Fin.sum_univ_two]
  norm_num

/-! ### A frequency-dependent fitness -/

-- Type `0` has the fitness `p_1`, the frequency of type `1`; type `1` has fitness `0`.
def fd : (Fin 2 → ℝ) → Fin 2 → ℝ := fun P => ![P 1 / (P 0 + P 1), 0]

-- Densities with the Lotka–Volterra velocities `1/2` and `0` at time `0`.
def Pd : ℝ → Fin 2 → ℝ := fun s => ![1 + s / 2, 1]

theorem hasDerivAt_Pd (k : Fin 2) : HasDerivAt (fun s => Pd s k) (fd (Pd 0) k * Pd 0 k) 0 := by
  fin_cases k
  · have h := ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add 1
    convert h using 1
    · funext s
      simp [Pd]
    · norm_num [fd, Pd]
  · simpa [fd, Pd] using hasDerivAt_const (0 : ℝ) (1 : ℝ)

-- The derivatives at time `0` of the fitnesses along the curve: `-1/8` and `0`.
def gd : Fin 2 → ℝ := ![-1 / 8, 0]

theorem hasDerivAt_fd (k : Fin 2) : HasDerivAt (fun s => fd (Pd s) k) (gd k) 0 := by
  fin_cases k
  · have hden : HasDerivAt (fun s : ℝ => 1 + s / 2 + 1) (1 / 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).div_const 2).const_add 1).add_const 1
    have h := HasDerivAt.div (hasDerivAt_const (0 : ℝ) (1 : ℝ)) hden (by norm_num)
    convert h using 1
    · funext s
      simp [fd, Pd]
    · norm_num [gd]
  · simpa [fd, Pd, gd] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

-- The mean fitness is stationary at time `0`, while the variance in fitness is `1/16`.
example :
    HasDerivAt (fun s => meanFitness (frequency (Pd s)) (fd (Pd s))) 0 0 ∧
      fitnessVariance (frequency (Pd 0)) (fd (Pd 0)) = 1 / 16 := by
  obtain ⟨-, -, -, hmean⟩ := lotkaVolterra_replicator_partial_change fd Pd 0
    (fun k => by fin_cases k <;> norm_num [Pd]) hasDerivAt_Pd
  have hvar : fitnessVariance (frequency (Pd 0)) (fd (Pd 0)) = 1 / 16 := by
    simp [fitnessVariance, meanFitness, frequency, fd, Pd, Fin.sum_univ_two]
    norm_num
  refine ⟨?_, hvar⟩
  convert (hmean gd hasDerivAt_fd).1 using 1
  rw [hvar]
  simp [frequency, Pd, gd, Fin.sum_univ_two]
  norm_num

/-! ### One type -/

-- With one type the variance in fitness is `0`.
example (f : (Fin 1 → ℝ) → Fin 1 → ℝ) (P : ℝ → Fin 1 → ℝ) (t : ℝ) (hpos : ∀ k, 0 < P t k)
    (hP : ∀ k, HasDerivAt (fun s => P s k) (f (P t) k * P t k) t) :
    fitnessVariance (frequency (P t)) (f (P t)) = 0 := by
  obtain ⟨hrep, hpartial, -⟩ := lotkaVolterra_replicator_partial_change f P t hpos hP
  rw [← hpartial, Fin.sum_univ_one, (hrep 0).deriv]
  simp [meanFitness, frequency, (hpos 0).ne']

end

end DomainsTest.Biology.PopulationGenetics.LotkaVolterraReplicator
