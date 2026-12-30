/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.WernerPPTDiscrimination
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

noncomputable section

open Matrix Finset WernerPPT Complex
open scoped Matrix ComplexOrder

namespace WernerPPTExamples

-- At equal priors, two qutrit copies have minimum error 1/8, attained by actual local readout.
example : IsLeast {v : ℝ | ∃ E, IsPPTTest E ∧ WernerPPT.error 3 2 (1/2) E = v} (1/8) ∧
    WernerPPT.error 3 2 (1/2) (comparisonEffect 3 2) = 1/8 := by
  have h := minimum_error (by decide : 2 ≤ 3) 2 (1/2) (by norm_num)
  norm_num at h; exact ⟨h.1, h.2.2⟩

-- With one qutrit copy and prior 9/10 for symmetric, using the zero effect beats comparison.
example : WernerPPT.error 3 1 (9/10) 0 = 1/10 ∧
    WernerPPT.error 3 1 (9/10) (comparisonEffect 3 1) = 9/20 := by
  have h := minimum_error (by decide : 2 ≤ 3) 1 (9/10) (by norm_num)
  have g := comparison_rates (by decide : 2 ≤ 3) 1
  have t := (normalized_copies (by decide : 2 ≤ 3) 1).2.2.2
  constructor
  · norm_num at h; exact h.2.2
  · rw [WernerPPT.error, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, g.2.1, g.2.2, t]
    norm_num

-- A single matching symbol prevents the antisymmetric decision, even if the other pair differs.
example : let a : Fin 2 → Fin 2 := ![0, 0]; let b : Fin 2 → Fin 2 := ![1, 0]
    comparisonEffect 2 2 (a, b) (a, b) = 0 := by
  intro a b; rw [comparisonEffect, Matrix.diagonal_apply_eq, ite_eq_right]; decide

-- Transpose both Bob coordinates, without taking a complex conjugate.
example : let a : Fin 2 → Fin 2 := ![0, 0]; let b : Fin 2 → Fin 2 := ![0, 1]
    let c : Fin 2 → Fin 2 := ![1, 1]; let e : Fin 2 → Fin 2 := ![1, 0]
    partialTranspose (Matrix.single (a, b) (c, e) Complex.I) (a, e) (c, b) = Complex.I := by
  intro a b c e; simp [partialTranspose]

-- On two qubits the singlet projector is an ordinary global decision effect, not a PPT one:
-- its partial transpose is negative on the unnormalized vector |00⟩+|11⟩.
example : ¬ IsPPTTest (antisymmetricState 2) := by
  intro h
  let v : Fin 2 × Fin 2 → ℂ := fun z ↦ if z.1 = z.2 then 1 else 0
  have hh := (h.2.2.1.dotProduct_mulVec_nonneg v).1
  norm_num [v, partialTranspose, antisymmetricState, swapMatrix, Complex.real_smul, Matrix.mulVec,
    dotProduct, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at hh

-- With no copies one can only guess, and the more likely state sets the optimum.
example : IsLeast {v : ℝ | ∃ E, IsPPTTest E ∧ WernerPPT.error 2 0 (3/4) E = v} (1/4) := by
  have h := (minimum_error (by decide : 2 ≤ 2) 0 (3/4) (by norm_num)).1
  norm_num at h; exact h

end WernerPPTExamples
