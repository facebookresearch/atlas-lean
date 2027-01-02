/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.QuasispeciesDistribution
import Mathlib.Analysis.Complex.ExponentialBounds

open Domains.Biology.Dynamics.QuasispeciesDistribution Real
open Domains.Biology.Dynamics.QuasispeciesSharpPeak
  (Genotype fitness mutationKernel hammingClass quasispeciesLimit)
open Domains.Biology.Dynamics.QuasispeciesLongGenome (mutationMatrix IsStationaryProb)
open WantedExt.Biology.QuasispeciesExcursionWanted (IsQuasispeciesStationary)

-- Above the error threshold (`4 e⁻¹ > 1`) a stationary vector with a positive master
-- concentration exists.
example : ∃ ρ, IsStationaryProb (sharpPeakFitness 4) 1 ρ ∧ 0 < ρ 0 := by
  refine (exists_isStationaryProb_pos_iff (by norm_num) zero_le_one).2 ?_
  have h := Real.exp_one_lt_d9
  rw [Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos 1)]
  linarith

-- Below it (`2 e⁻¹ < 1`) there is none.
example : ¬ ∃ ρ, IsStationaryProb (sharpPeakFitness 2) 1 ρ ∧ 0 < ρ 0 := by
  rw [exists_isStationaryProb_pos_iff (by norm_num) zero_le_one, Real.exp_neg,
    ← div_eq_mul_inv, one_lt_div (Real.exp_pos 1)]
  have h := Real.exp_one_gt_d9
  linarith

-- Without mutation (`a = 0`) all the mass sits on the master class.
example : quasispeciesLimit 2 0 0 = 1 := by
  rw [(isStationaryProb_quasispeciesLimit (σ := 2) (a := 0) (by norm_num) le_rfl
    (by norm_num)).2.1]
  norm_num

-- At `a = 0` the generating function, evaluated at `X = 5`, is `1`.
example : HasSum (fun k => quasispeciesLimit 3 0 k * 5 ^ k) 1 := by
  have h := hasSum_quasispeciesLimit_mul_pow (σ := 3) (by norm_num) 0 (X := 5)
    (by norm_num)
  convert h using 1
  norm_num

-- The Stirling form for `k = 1` and `σ = 2`: `y(1) = 2 a (2 e^{-a} - 1)`.
example (a : ℝ) : quasispeciesLimit 2 a 1 = 2 * a * (2 * Real.exp (-a) - 1) := by
  rw [quasispeciesLimit_eq_sum_stirlingSecond (by norm_num) a le_rfl, Finset.Icc_self,
    Finset.sum_singleton, Nat.stirlingSecond_self]
  norm_num
  ring

-- Offspring of the master sequence, lumped by Hamming class.
example (q : ℝ) (w : Genotype 2 3) (k : Fin 4) :
    ∑ v ∈ hammingClass 2 3 w k, mutationKernel 2 3 q w v = mutationMatrix 2 3 q 0 k :=
  sum_mutationKernel_hammingClass le_rfl q (by simp) k

-- Lumping a stationary solution of the genotype system.
example (σ q : ℝ) (w : Genotype 2 3) (x : Genotype 2 3 → ℝ)
    (hx : IsQuasispeciesStationary (Genotype 2 3) (fitness σ w)
      (Matrix.of (mutationKernel 2 3 q)) x) :
    IsQuasispeciesStationary (Fin 4) (fun i => sharpPeakFitness σ i) (mutationMatrix 2 3 q)
      (fun i => ∑ v ∈ hammingClass 2 3 w i, x v) :=
  isQuasispeciesStationary_lump le_rfl hx
