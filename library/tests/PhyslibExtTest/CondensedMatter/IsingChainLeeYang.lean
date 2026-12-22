/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.IsingChainLeeYang

import Mathlib.Tactic.Ring

open Filter Topology
open PhyslibExt.CondensedMatter.IsingChainLeeYang
open WantedExt.Analysis.IsingChainTransferMatrixWanted

namespace PhyslibExtTest.CondensedMatter.IsingChainLeeYang

-- The one-site self-bond changes the weight, but its zero remains at iπ/2.
example (K : ℝ) (hK : 0 ≤ K) :
    partition 1 K ((Real.pi / 2 : ℝ) * Complex.I) = 0 := by
  have hp : zeroPhase 1 0 = Real.pi / 2 := by norm_num [zeroPhase]
  simpa [zeroAngle, hp, Real.cos_pi_div_two] using partition_zeroAngle 1 K hK 0

-- The two-site periodic bond occurs twice: the two weights are exp(±2K).
example (K : ℝ) :
    partition 2 K 0 = 2 * (Real.exp (2 * K) : ℂ) + 2 * (Real.exp (-2 * K) : ℂ) := by
  rw [partition_eq_trace]
  simp [pow_two, Matrix.trace, Matrix.mul_apply, transfer,
    StatMech.Ising.spin, Complex.ofReal_exp, ← Complex.exp_add]
  ring_nf

-- At zero coupling every displayed zero coincides; no distinctness is assumed.
example (N k : ℕ) : zeroAngle 0 N k = Real.pi / 2 := by
  simp [zeroAngle, radius]

-- Actual zeros occur in conjugate imaginary-field pairs for a three-site chain.
example (K : ℝ) (hK : 0 ≤ K) :
    partition 3 K ((zeroAngle K 3 1 : ℂ) * Complex.I) = 0 ∧
      partition 3 K (-((zeroAngle K 3 1 : ℂ) * Complex.I)) = 0 :=
  ⟨partition_zeroAngle 3 K hK 1, partition_zeroAngle_neg 3 K hK 1⟩

-- Independent spins have no zero strictly inside the π/2 gap, at any positive length.
example (N : ℕ) [NeZero N] (θ : ℝ) (hθ : |θ| < Real.pi / 2) :
    partition N 0 ((θ : ℂ) * Complex.I) ≠ 0 := by
  apply partition_ne_zero_of_lt_edge N 0 θ le_rfl
  simpa [edge] using hθ

-- Half the first zero angle is strictly inside the actual finite-volume zero-free region.
example (K : ℝ) (hK : 0 ≤ K) :
    partition 5 K (((zeroAngle K 5 0 / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  have hp : 0 < zeroAngle K 5 0 := (edge_pos K).trans_le (edge_le_zeroAngle K 5 0)
  apply partition_ne_zero_before_first_zero 5 K (zeroAngle K 5 0 / 2) hK
  rw [abs_of_pos (by positivity)]
  linarith

-- Restoring β=2 agrees with the existing real Gibbs model, with both parameters rescaled.
example (J H : ℝ) : partition 3 (2 * J) ((2 * H : ℝ) : ℂ) = (chainZ 3 J 2 H : ℂ) :=
  partition_rescaled 3 2 J H

-- The thermodynamic edge is reached by a sequence of actual finite-volume Gibbs zeros.
example (K : ℝ) (hK : 0 ≤ K) :
    (∀ n : ℕ, partition (n + 1) K ((zeroAngle K (n + 1) 0 : ℂ) * Complex.I) = 0) ∧
      Filter.Tendsto (fun n : ℕ => zeroAngle K (n + 1) 0) Filter.atTop (𝓝 (edge K)) :=
  ⟨fun n => partition_zeroAngle (n + 1) K hK 0, leading_zero_tendsto K⟩

#print axioms partition_rescaled
#print axioms partition_eq_trace
#print axioms partition_imaginary
#print axioms reduced_trace_powers
#print axioms partition_zeroAngle
#print axioms partition_zeroAngle_neg
#print axioms edge_pos
#print axioms edge_le_zeroAngle
#print axioms leading_zero_tendsto
#print axioms partition_ne_zero_of_lt_edge
#print axioms partition_ne_zero_before_first_zero
#print axioms edge_tendsto_zero

end PhyslibExtTest.CondensedMatter.IsingChainLeeYang
