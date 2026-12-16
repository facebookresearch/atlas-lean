/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.IsingChainDecimation
import Mathlib.Tactic.NormNum

/-!
# Tests for the decimation renormalization group of the Ising chain

The one-site ring has partition function `2 e^{J}`, so the ring identity at `N = 1` gives the
two-site ring `4 cosh 2K`. The examples also instantiate the decimation identity for opposite
spins, the ring identity on six sites, the recursion of `tanh`, the free energy, and the flow of
`R` at `K = 1`.
-/

open Filter Topology
open WantedExt.Analysis.IsingChainTransferMatrixWanted

namespace PhyslibExtTest.CondensedMatter.IsingChainDecimation

/-- The one-site ring: its bond joins the spin to itself, so `Z₁(J) = λ₊ + λ₋ = 2 e^{J}`. -/
private theorem chainZ_one (J : ℝ) : chainZ 1 J 1 0 = 2 * Real.exp J := by
  have h := ising_chain_transfer_matrix_solution.1 1 (by decide) J 0 1 one_pos
  rw [h.1, h.2.1, pow_one, pow_one, lambdaPlus, lambdaMinus]
  simp only [one_mul, Real.cosh_zero, mul_one]
  ring

/-- The two-site ring, from the ring identity at `N = 1`: `Z₂(K) = √(4 cosh 2K) · 2 e^{K'}`, with
`e^{K'} = √(cosh 2K)`, so `Z₂(K) = 4 cosh 2K`. -/
example (K : ℝ) (hK : 0 < K) : chainZ 2 K 1 0 = 4 * Real.cosh (2 * K) := by
  have h := (StatMech.Ising.ising_chain_decimation_rg.1 K hK).2.2.1 1
  rw [pow_one, chainZ_one, Real.exp_half, Real.exp_log (Real.cosh_pos _)] at h
  rw [h, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  have hc := Real.mul_self_sqrt (Real.cosh_pos (2 * K)).le
  linear_combination 4 * hc

/-- Opposite spins: summing the decimated spin between `+1` and `-1` gives `2`. -/
example (K : ℝ) (hK : 0 < K) :
    2 = Real.sqrt (4 * Real.cosh (2 * K)) *
      Real.exp (Real.log (Real.cosh (2 * K)) / 2 * 1 * -1) := by
  have h := (StatMech.Ising.ising_chain_decimation_rg.1 K hK).2.1 1 (-1) (Or.inl rfl)
    (Or.inr rfl)
  rw [show K * (1 + -1) = 0 by ring, Real.cosh_zero, mul_one] at h
  exact h

/-- Six sites decimate to three. -/
example (K : ℝ) (hK : 0 < K) : chainZ 6 K 1 0 =
    Real.sqrt (4 * Real.cosh (2 * K)) ^ 3 * chainZ 3 (Real.log (Real.cosh (2 * K)) / 2) 1 0 :=
  (StatMech.Ising.ising_chain_decimation_rg.1 K hK).2.2.1 3

/-- The recursion `tanh K' = tanh² K` at `K = 1`. -/
example : Real.tanh (Real.log (Real.cosh (2 * 1)) / 2) = Real.tanh 1 ^ 2 :=
  (StatMech.Ising.ising_chain_decimation_rg.1 1 one_pos).1.2.1

/-- The renormalization equation of the free energy at `K = 1`. -/
example : freeEnergy 1 (1, 0) = -Real.log (2 * Real.sqrt (Real.cosh (2 * 1))) / 2 +
    freeEnergy (Real.log (Real.cosh (2 * 1)) / 2) (1, 0) / 2 :=
  (StatMech.Ising.ising_chain_decimation_rg.1 1 one_pos).2.2.2

/-- The coupling `1` decreases under one step and flows to `0`. -/
example : 0 < Real.log (Real.cosh (2 * 1)) / 2 ∧ Real.log (Real.cosh (2 * 1)) / 2 < 1 ∧
    Tendsto (fun n : ℕ => (fun K : ℝ => Real.log (Real.cosh (2 * K)) / 2)^[n] 1) atTop
      (𝓝 0) :=
  ⟨(StatMech.Ising.ising_chain_decimation_rg.2.2.2.2.1 1 one_pos).1,
    (StatMech.Ising.ising_chain_decimation_rg.2.2.2.2.1 1 one_pos).2,
    StatMech.Ising.ising_chain_decimation_rg.2.2.2.2.2 1 zero_le_one⟩

end PhyslibExtTest.CondensedMatter.IsingChainDecimation
