/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.RicciardiTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the Ricciardi transfer function
-/

namespace DomainsTest.Biology.Neuroscience.RicciardiTransfer

open MeasureTheory Real Set
open Domains.Biology.Neuroscience.RicciardiTransfer

-- A neuron with time constant 20 ms, leak potential -70 mV, threshold -50 mV, reset potential
-- -60 mV and refractory period 2 ms.
noncomputable def cortical : LIFNeuron :=
  ⟨20, -70, -50, -60, 2, by norm_num, by norm_num, by norm_num⟩

-- Its rate is positive and at most one spike per refractory period, whatever the input.
example (μ : ℝ) (σ : {σ : ℝ // 0 < σ}) :
    0 < transferFunction cortical μ σ ∧ transferFunction cortical μ σ ≤ 1 / 2 := by
  refine ⟨transferFunction_pos cortical μ σ, ?_⟩
  have h := transferFunction_le_inv_tref cortical μ σ (by norm_num [cortical])
  norm_num [cortical] at h ⊢
  exact h

-- At the rate `φ(μ, σ)`, the stationary profile and the refractory mass add up to one.
example (μ : ℝ) (σ : {σ : ℝ // 0 < σ}) :
    (∫ v in Iio cortical.θ, 2 * transferFunction cortical μ σ * cortical.τ / σ *
      rexp (-((v - cortical.VL - μ) ^ 2) / σ ^ 2) *
      ∫ u in ((v - cortical.VL - μ) / σ)..((cortical.θ - cortical.VL - μ) / σ),
        (Ici ((cortical.Vr - cortical.VL - μ) / σ)).indicator (fun _ => (1 : ℝ)) u *
          rexp (u ^ 2)) + transferFunction cortical μ σ * cortical.tref = 1 := by
  rw [(integral_stationaryProfile cortical μ σ _).2]
  have h := inv_transferFunction cortical μ σ
  have hpos := transferFunction_pos cortical μ σ
  calc _ = transferFunction cortical μ σ * (transferFunction cortical μ σ)⁻¹ := by
        rw [h]
        ring
    _ = 1 := mul_inv_cancel₀ hpos.ne'

-- A larger mean input gives a strictly larger rate.
example (σ : {σ : ℝ // 0 < σ}) :
    transferFunction cortical 10 σ < transferFunction cortical 15 σ :=
  strictMono_transferFunction cortical σ (by norm_num)

-- One population driven by a fixed input: its transfer-function value is self-consistent, so
-- the relaxation field vanishes there and the constant path solves the relaxation dynamics.
example (μ : ℝ) (σ : {σ : ℝ // 0 < σ}) (τ : Fin 1 → {τ : ℝ // 0 < τ}) :
    relaxationField cortical (fun _ _ => μ) (fun _ _ => σ) τ
        (fun _ => transferFunction cortical μ σ) = 0 ∧
      ∀ t : ℝ, HasDerivAt (fun _ : ℝ => fun _ : Fin 1 => transferFunction cortical μ σ)
        (relaxationField cortical (fun _ _ => μ) (fun _ _ => σ) τ
          (fun _ => transferFunction cortical μ σ)) t := by
  have h : IsSelfConsistent (P := 1) cortical (fun _ _ => μ) (fun _ _ => σ)
      (fun _ => transferFunction cortical μ σ) :=
    (isSelfConsistent_iff _ _ _ _).2 fun _ => rfl
  exact ⟨(isSelfConsistent_iff_relaxationField_eq_zero _ _ _ τ _).1 h,
    (isSelfConsistent_iff_hasDerivAt_const _ _ _ τ _).1 h⟩

-- The zero rate is not self-consistent, because the transfer function is positive, so the
-- relaxation field does not vanish there.
example (μ : ℝ) (σ : {σ : ℝ // 0 < σ}) (τ : Fin 1 → {τ : ℝ // 0 < τ}) :
    relaxationField cortical (fun _ _ => μ) (fun _ _ => σ) τ 0 ≠ 0 := by
  rw [Ne, ← isSelfConsistent_iff_relaxationField_eq_zero, isSelfConsistent_iff]
  intro h
  have h0 := h 0
  have hpos := transferFunction_pos cortical μ σ
  simp only [Pi.zero_apply] at h0
  linarith

end DomainsTest.Biology.Neuroscience.RicciardiTransfer
