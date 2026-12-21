/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.UnambiguousDiscrimination
import Mathlib.Tactic.NormNum

open Complex
namespace UnambiguousDiscriminationExamples

private def scores {d : Type*} [Fintype d] [DecidableEq d] (ψ φ : Ket d) : Set ℝ :=
  {s | ∃ M : POVM (Fin 3) d,
    (M.measure (MState.pure ψ) 1 : ℝ) = 0 ∧ (M.measure (MState.pure φ) 0 : ℝ) = 0 ∧
    s = ((M.measure (MState.pure ψ) 0 : ℝ) + (M.measure (MState.pure φ) 1 : ℝ))/2}

private noncomputable abbrev e₀ := Ket.basis (0 : Fin 2)
private noncomputable abbrev e₁ := Ket.basis (1 : Fin 2)
private noncomputable def tilted : Ket (Fin 2) where
  vec := ![(3/5) * I, 4/5]
  normalized' := by norm_num [Fin.sum_univ_two, norm_mul]
private noncomputable def phased : Ket (Fin 2) where
  vec := ![I, 0]
  normalized' := by norm_num [Fin.sum_univ_two]

private lemma overlap (φ : Ket (Fin 2)) : Braket.dot (e₀ : Bra (Fin 2)) φ = φ 0 := by
  simp [Braket.dot, Ket.basis, Ket.apply]

-- Orthogonal labels: some error-free POVM has no inconclusive outcomes on either input.
example : IsGreatest (scores e₀ e₁) 1 := by
  have h := POVM.ivanovic_dieks_peres e₀ e₁
  rw [overlap, show e₁ 0 = 0 by simp [Ket.basis, Ket.apply], norm_zero, sub_zero] at h
  exact h

-- Same ray, different phase: even though the kets are distinct, every error-free strategy
-- has zero average success probability.
example : IsGreatest (scores e₀ phased) 0 := by
  have h := POVM.ivanovic_dieks_peres e₀ phased
  rw [overlap, show phased 0 = I by rfl, Complex.norm_I, sub_self] at h
  exact h

-- The overlap is 3i/5, not a real number; taking its real part instead of its modulus
-- would incorrectly predict perfect discrimination.
example : IsGreatest (scores e₀ tilted) (2/5) := by
  have h := POVM.ivanovic_dieks_peres e₀ tilted
  have hs : 1 - ‖tilted 0‖ = (2/5 : ℝ) := by norm_num [tilted, Ket.apply, norm_mul]
  rw [overlap, hs] at h
  exact h

end UnambiguousDiscriminationExamples
