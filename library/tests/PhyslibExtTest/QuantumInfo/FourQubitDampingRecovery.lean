/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.FourQubitDampingRecovery
import Mathlib.Tactic.NormNum

noncomputable section

open FourQubitDamping PhyslibExt.QuantumInfo.GeneralizedAmplitudeDamping Matrix Complex
open scoped Matrix ComplexConjugate

namespace FourQubitDampingExamples

-- The two weight-two words in the code are a coherent superposition, not two messages.
example : encodingMatrix ![0, 0, 1, 1] 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ∧
    encodingMatrix ![0, 1, 0, 1] 1 = 0 ∧ encodingMatrix ![1, 1, 1, 1] 0 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (encoding_columns ![0, 0, 1, 1]).2
  · simpa using (encoding_columns ![0, 1, 0, 1]).2
  · rw [(encoding_columns _).1]; norm_num

-- The matched no-loss Kraus operator is diagonal on the logical space. The two diagonal amplitudes
-- differ at positive damping.
example : let p : Parameters := ⟨3/4, 0, by norm_num, by simp⟩
    recoveryKraus 0 * p.tensorKraus (0 : Fin 4 → Fin 4) * encodingMatrix =
      Matrix.diagonal ![(17 : ℂ)/32, 1/4] := by
  intro p; rw [matched_no_loss (3/4) (by norm_num)]
  apply congrArg Matrix.diagonal; funext i; fin_cases i <;> norm_num

-- At `γ = 9/25` the matched third-site jump has smaller amplitude on logical zero than on logical
-- one.
example : let p : Parameters := ⟨9/25, 0, by norm_num, by simp⟩
    let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    recoveryKraus 3 * p.tensorKraus (fun i : Fin 4 ↦ if i = 2 then 1 else 0) * encodingMatrix =
      Matrix.diagonal ![c * (192/625), c * (12/25)] := by
  intro p c
  have h := matched_single_loss (9/25) (by norm_num) (2 : Fin 4)
  dsimp only at h
  have hγ : Real.sqrt (9/25) = 3/5 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  have hq : Real.sqrt (1-9/25) = 4/5 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  rw [hγ, hq] at h
  apply h.trans; apply congrArg Matrix.diagonal; funext i; fin_cases i <;> norm_num [c] <;> ring

/-- A Bell ket with relative phase $i$, on the untouched reference and the logical qubit. -/
private def phaseBell : Ket (Fin 2 × Fin 2) :=
  ⟨fun x ↦ if x.1 = x.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (if x.1 = 0 then 1 else Complex.I) else 0, by
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]⟩

-- This reference input has a nonzero imaginary coherence between its two Schmidt labels.
example : (MState.pure phaseBell).m (0, 0) (1, 1) = -Complex.I / 2 := by
  change phaseBell (0, 0) * conj (phaseBell (1, 1)) = _
  have hc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1/2 : ℂ) := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  change phaseBell.vec (0, 0) * conj (phaseBell.vec (1, 1)) = _
  norm_num [phaseBell] at *; linear_combination -Complex.I * hc

-- At γ=1/4 the five matched branches guarantee 99/128 for this reference-entangled state.
example : 99/128 ≤ referenceFidelity (recoveredChannel (1/4) (by norm_num)) phaseBell := by
  have h := (fidelity_bound (1/4) (by norm_num) phaseBell).1
  norm_num at h ⊢; exact h

end FourQubitDampingExamples
