/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BalancedQuantizerLogLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

open InformationTheory
open scoped BigOperators ENNReal

private noncomputable abbrev fairBlock := PMF.uniformFintype (Bool × Bool)

private theorem fair_first : fairBlock.map Prod.fst = PMF.uniformFintype Bool := by
  classical
  apply PMF.ext
  intro b
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ b) (PMF.apply_ne_top _ b)).mp
  rw [PMF.toReal_map_fst_apply, Fintype.sum_bool]
  norm_num [fairBlock, PMF.uniformFintype_apply, Fintype.card_prod]

private theorem fairBlock_entropy : shannonEntropy fairBlock = 2 := by
  have h := (shannonEntropy_eq_logb_card_iff fairBlock).mpr rfl
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  simpa [Fintype.card_prod, h4] using h

-- Revealing the first of two independent fair bits leaves exactly one bit of block loss.
-- No competing binary encoder, paired with any probabilistic report, improves on it.
example :
    ∃ D : Bool → PMF (Bool × Bool),
      (∑ x, fairBlock x * surprisal (D x.1 x)) = 1 ∧
      ∀ (g : Bool × Bool → Bool) (R : Bool → PMF (Bool × Bool)),
        (1 : ℝ≥0∞) ≤ ∑ x, fairBlock x * surprisal (R (g x) x) := by
  obtain ⟨K, _, _, hk, _, hglobal⟩ := balanced_quantizer_log_loss (M := Bool) fairBlock
  have hbit : shannonEntropy (fairBlock.map Prod.fst) = 1 := by
    have h := (shannonEntropy_eq_logb_card_iff (fairBlock.map Prod.fst)).mpr fair_first
    simpa [Real.logb_self_eq_one one_lt_two] using h
  have hv : (∑ x, fairBlock x * surprisal (K Prod.fst x.1 x)) = 1 := by
    have h := (hk Prod.fst).1
    simpa [fairBlock_entropy, hbit, show (2:ℝ)-1=1 by norm_num] using h
  refine ⟨K Prod.fst, hv, ?_⟩
  intro g R
  simpa only [hv] using hglobal Prod.fst fair_first g R

-- A deterministic source can already have zero loss with a constant message.
-- Optimality does not require uniform output when balancing is impossible.
example :
    ∃ D : Bool → PMF Bool,
      (∑ x, (PMF.pure true) x * surprisal (D false x)) = 0 := by
  let p : PMF Bool := PMF.pure true
  let f : Bool → Bool := fun _ => false
  obtain ⟨K, _, _, hk, _, _⟩ := balanced_quantizer_log_loss (M := Bool) p
  refine ⟨K f, ?_⟩
  have h := (hk f).1
  simpa [p, f, PMF.pure_map, shannonEntropy_pure] using h

-- Posterior rows after revealing the first of two independent fair bits: probability `1/2` on each
-- block in the fibre of the message, and `0` off it.
example : ∃ K : Bool → PMF (Bool × Bool),
    (∀ b, K true (true, b) = 2⁻¹) ∧ ∀ b, K true (false, b) = 0 := by
  obtain ⟨K, hon, hoff, -⟩ := balanced_quantizer_log_loss (M := Bool) fairBlock
  have hm : fairBlock.map Prod.fst true = 2⁻¹ := by
    rw [fair_first, PMF.uniformFintype_apply, Fintype.card_bool]; norm_num
  have hp (x : Bool × Bool) : fairBlock x = 4⁻¹ := by
    rw [PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_bool]; norm_num
  refine ⟨K Prod.fst, fun b => ?_, fun b => ?_⟩
  · have h := hon Prod.fst (true, b)
    simp only [hm, hp] at h
    have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
    calc K Prod.fst true (true, b) = 2 * (2⁻¹ * K Prod.fst true (true, b)) := by
          rw [← mul_assoc, h2, one_mul]
      _ = 2 * 4⁻¹ := by rw [h]
      _ = 2⁻¹ := by
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
            ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc, h2,
            one_mul]
  · have h := hoff Prod.fst true (false, b) (by simp)
    rw [hm] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)

-- A row of a message of probability zero is unconstrained: replacing it keeps the posterior
-- equation and the attained loss.
example (q : PMF Bool) : ∃ K : Bool → PMF Bool,
    let D := Function.update K false q
    (∀ x, ((PMF.pure true).map id) (id x) * D (id x) x = (PMF.pure true) x) ∧
      (∀ m x, m ≠ id x → ((PMF.pure true).map id) m * D m x = 0) ∧
      (∑ x, (PMF.pure true) x * surprisal (D (id x) x)) =
        ∑ x, (PMF.pure true) x * surprisal (K (id x) x) := by
  obtain ⟨K, hon, hoff, -⟩ := balanced_quantizer_log_loss (M := Bool) (PMF.pure true)
  refine ⟨K id, fun x => ?_, fun m x h => ?_, ?_⟩
  · cases x
    · simp [PMF.pure_apply]
    · simpa [Function.update_of_ne] using hon id true
  · cases m
    · simp [PMF.pure_apply]
    · simpa [Function.update_of_ne] using hoff id true x h
  · simp [PMF.pure_apply]

-- An incorrect zero prediction: a report giving probability zero to a possible block has
-- infinite loss.
example : (∑ x, fairBlock x * surprisal ((PMF.pure (true, true) : PMF (Bool × Bool)) x)) = ∞ := by
  refine ENNReal.sum_eq_top.mpr ⟨(false, false), Finset.mem_univ _, ?_⟩
  have h0 : (PMF.pure (true, true) : PMF (Bool × Bool)) (false, false) = 0 := by
    simp [PMF.pure_apply]
  rw [h0, surprisal_zero]
  exact ENNReal.mul_top (by simp [fairBlock, PMF.uniformFintype_apply])
