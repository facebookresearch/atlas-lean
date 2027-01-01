/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.AutoDecon

/-!
# Tests for AutoDecon fit and insertion index
-/

noncomputable section

namespace DomainsTest.Biology.Physiology.AutoDecon

open Domains.Biology.Physiology.AutoDecon WantedExt.Biology.PulsatileSecretionConvolutionWanted
open scoped NNReal

variable {K n : ℕ} (S₀ secretionSD C₀ : ℝ)
  (PP H : Fin K → ℝ) (hS₀ : 0 < S₀) (hH : ∀ k, 0 < H k)
  (hSD : 0 < secretionSD) (E : ℝ → ℝ)
  (hE :
    (∃ HL : ℝ, 0 < HL ∧
      ∀ s : ℝ, 0 ≤ s → E s = Real.exp (-Real.log 2 * s / HL)) ∨
    (∃ HL₁ HL₂ f₂ : ℝ, 0 < HL₁ ∧ 0 < HL₂ ∧ 0 ≤ f₂ ∧ f₂ ≤ 1 ∧
      ∀ s : ℝ, 0 ≤ s →
        E s = (1 - f₂) * Real.exp (-Real.log 2 * s / HL₁) +
          f₂ * Real.exp (-Real.log 2 * s / HL₂)))
  (t : Fin n → ℝ≥0) (Y : Fin n → ℝ) (SEM : Fin n → {x : ℝ // 0 < x}) (z Hz : ℝ)

-- For positive heights the affine extension gives the actual (K + 1)-event fit.
private theorem fit_eq_of_pos (hHz : 0 < Hz) :
    (fitAndInsertionIndex S₀ secretionSD C₀ PP H hS₀ hH hSD E hE t Y SEM z Hz).1 =
      let M := convolutionModel (K + 1) S₀ secretionSD C₀ (Fin.cons z PP) (Fin.cons Hz H)
        hS₀ (by simp [Fin.forall_fin_succ, hH, hHz]) hSD E hE
      ∑ i, ((Y i - M.1.2 (t i)) / (SEM i).val) ^ 2 := by
  let A := convolutionModel K S₀ secretionSD C₀ PP H hS₀ hH hSD E hE
  let B (h : ℝ) (hh : 0 < h) := convolutionModel (K + 1) S₀ secretionSD C₀ (Fin.cons z PP)
    (Fin.cons h H) hS₀ (by simp [Fin.forall_fin_succ, hH, hh]) hSD E hE
  have affine (s : ℝ) (hs : 0 ≤ s) :
      (B Hz hHz).1.2 s = A.1.2 s + Hz * ((B 1 one_pos).1.2 s - A.1.2 s) := by
    rw [← sub_eq_iff_eq_add', (B Hz hHz).2.2.2.2 s hs, (B 1 one_pos).2.2.2.2 s hs,
      A.2.2.2.2 s hs, (B Hz hHz).2.2.1, (B 1 one_pos).2.2.1, A.2.2.1,
      add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
      ← intervalIntegral.integral_sub ((B Hz hHz).2.2.2.1 s hs) (A.2.2.2.1 s hs),
      ← intervalIntegral.integral_sub ((B 1 one_pos).2.2.2.1 s hs) (A.2.2.2.1 s hs),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hs] at hx
    dsimp only
    rw [(B Hz hHz).2.1 x hx.1, (B 1 one_pos).2.1 x hx.1, A.2.1 x hx.1]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  dsimp only [fitAndInsertionIndex]
  apply Finset.sum_congr rfl
  intro i _
  rw [affine (t i) (t i).coe_nonneg]

-- The index is the page's case formula for the derivative of the fit in the trial height.
example : (fitAndInsertionIndex S₀ secretionSD C₀ PP H hS₀ hH hSD E hE t Y SEM z Hz).2 =
    let F h := (fitAndInsertionIndex S₀ secretionSD C₀ PP H hS₀ hH hSD E hE t Y SEM z h).1
    if deriv F Hz < 0 then -deriv F Hz else 0 := by
  dsimp only [fitAndInsertionIndex]
  split_ifs with h
  · exact max_eq_right (neg_nonneg.mpr h.le)
  · exact max_eq_left (neg_nonpos.mpr (not_lt.mp h))

example : fitAndInsertionIndex S₀ secretionSD C₀ PP H hS₀ hH hSD E hE ![] ![] ![] z Hz =
    (0, 0) := by
  simp [fitAndInsertionIndex]

-- At time zero the initial concentration is independent of the inserted burst.
example : fitAndInsertionIndex 1 1 2 ![] ![] one_pos (fun k => k.elim0) one_pos
    (fun s => Real.exp (-Real.log 2 * s / 1)) (.inl ⟨1, one_pos, fun _ _ => rfl⟩)
    ![0] ![8] ![⟨2, two_pos⟩] 3 0 = (9, 0) := by
  norm_num [fitAndInsertionIndex, convolutionModel]

example : assaySEM 6 20 20 = 5 := by
  norm_num [assaySEM, Real.sqrt_eq_iff_mul_self_eq_of_pos]

end DomainsTest.Biology.Physiology.AutoDecon
