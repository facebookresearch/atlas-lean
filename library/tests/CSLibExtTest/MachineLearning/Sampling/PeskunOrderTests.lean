/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Sampling.PeskunOrder
import Mathlib.Tactic.NormNum

/-!
# Tests for the Peskun order

* Two states with the uniform law and the proposal that moves to the other state: for the
  indicator of a state, the Metropolis–Hastings chain has asymptotic variance $0$, Barker's rule
  has $1/4$, and the variance is $1/4$, so the upper bound $2 v_{MH} + \operatorname{Var}_\pi(f)$
  for Barker's rule is attained.

Every hypothesis of the example is proved: the Metropolis–Hastings and Barker matrices are
computed, their detailed balance is checked, and solutions of both Poisson equations are given.
-/

open Finset Matrix ProbabilityTheory MathlibExt.Probability
open MathlibExt.Probability.AbsoluteSpectralGap Cslib.MachineLearning.Sampling
open scoped ENNReal

-- The uniform law on the two states.
private noncomputable def half : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by simp only [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)

-- The proposal that moves to the other state.
private noncomputable def swapProposal (b : Bool) : PMF Bool := PMF.pure (!b)

private lemma half_toReal (b : Bool) : (half b).toReal = 1 / 2 := by
  simp [half]

private lemma swap_toReal (b c : Bool) : (swapProposal b c).toReal = if c = !b then 1 else 0 := by
  cases b <;> cases c <;> simp [swapProposal, PMF.pure_apply]

-- The Metropolis–Hastings chain of the swap proposal moves to the other state with probability 1.
private lemma mhMatrix_swap (b c : Bool) :
    mhMatrix half swapProposal b c = if c = !b then 1 else 0 := by
  have hoff : ∀ b, mhMatrix half swapProposal b (!b) = 1 := by
    intro b
    change (mhStep half swapProposal b (!b)).toReal = 1
    rw [mhStep_apply_of_ne (by cases b <;> simp), mhAccept]
    cases b <;> simp [half, swapProposal, PMF.pure_apply, ENNReal.div_self]
  have hrow := (mem_rowStochastic_iff_sum.1 (mhMatrix_mem_rowStochastic half swapProposal)).2
  cases b <;> cases c
  · have := hrow false; simp at this; have h1 := hoff false; simp at h1
    simp; linarith
  · simpa using hoff false
  · simpa using hoff true
  · have := hrow true; simp at this; have h1 := hoff true; simp at h1
    simp; linarith

-- Barker's chain of the swap proposal moves with probability one half.
private lemma barker_swap (b c : Bool) :
    acceptanceMatrix (fun x y => (swapProposal x y).toReal)
      (barkerAcceptance (fun x => (half x).toReal) fun x y => (swapProposal x y).toReal) b c =
      1 / 2 := by
  cases b <;> cases c <;>
    simp [acceptanceMatrix, barkerAcceptance, swap_toReal, half_toReal] <;> norm_num

-- With the swap proposal and the uniform law on two states, Metropolis–Hastings has
-- asymptotic variance 0 for the indicator of a state, Barker's rule has 1/4, and 1/4 is also
-- twice the first plus the variance: the upper bound for Barker's rule is attained.
example :
    asymptoticVariance (fun x => (half x).toReal) (mhMatrix half swapProposal)
        (fun b => if b then 1 else 0) = 0 ∧
      asymptoticVariance (fun x => (half x).toReal)
        (acceptanceMatrix (fun x y => (swapProposal x y).toReal)
          (barkerAcceptance (fun x => (half x).toReal) fun x y => (swapProposal x y).toReal))
        (fun b => if b then 1 else 0) = 1 / 4 ∧
      DirichletForm.weightedVariance (fun x => (half x).toReal) (fun b => if b then 1 else 0) =
        1 / 4 := by
  have hπ : ∀ x, 0 ≤ (half x).toReal := fun _ => ENNReal.toReal_nonneg
  have hc : (fun b : Bool =>
      (if b then (1 : ℝ) else 0) - ∑ y, (half y).toReal * (if y then 1 else 0)) =
      fun b => if b then 1 / 2 else -1 / 2 := by
    funext b; cases b <;> simp [half_toReal] <;> norm_num
  -- Metropolis–Hastings: half the centred indicator solves the Poisson equation.
  have hMrev : IsDetailedBalance (fun x => (half x).toReal) (mhMatrix half swapProposal) := by
    intro x y; cases x <;> cases y <;> simp [half_toReal, mhMatrix_swap]
  have hMg : (fun b => if b then (1 : ℝ) / 4 else -1 / 4) -
      mhMatrix half swapProposal *ᵥ (fun b => if b then (1 : ℝ) / 4 else -1 / 4) =
      fun b => (if b then (1 : ℝ) else 0) - ∑ y, (half y).toReal * (if y then 1 else 0) := by
    rw [hc]; funext b
    cases b <;> simp [mulVec, dotProduct, mhMatrix_swap] <;> norm_num
  -- Barker: the centred indicator solves the Poisson equation.
  have hB : acceptanceMatrix (fun x y => (swapProposal x y).toReal)
      (barkerAcceptance (fun x => (half x).toReal) fun x y => (swapProposal x y).toReal) ∈
      rowStochastic ℝ Bool := by
    rw [mem_rowStochastic_iff_sum]
    exact ⟨fun x y => by rw [barker_swap]; norm_num,
      fun x => by simp only [Fintype.sum_bool, barker_swap]; norm_num⟩
  have hBrev : IsDetailedBalance (fun x => (half x).toReal)
      (acceptanceMatrix (fun x y => (swapProposal x y).toReal)
        (barkerAcceptance (fun x => (half x).toReal) fun x y => (swapProposal x y).toReal)) := by
    intro x y; rw [barker_swap, barker_swap]; simp [half_toReal]
  have hBh : (fun b => if b then (1 : ℝ) / 2 else -1 / 2) -
      acceptanceMatrix (fun x y => (swapProposal x y).toReal)
        (barkerAcceptance (fun x => (half x).toReal) fun x y => (swapProposal x y).toReal) *ᵥ
        (fun b => if b then (1 : ℝ) / 2 else -1 / 2) =
      fun b => (if b then (1 : ℝ) else 0) - ∑ y, (half y).toReal * (if y then 1 else 0) := by
    rw [hc]; funext b
    cases b <;> simp [mulVec, dotProduct, barker_swap] <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [(asymptoticVariance_eq_of_poisson hπ (mhMatrix_mem_rowStochastic half swapProposal)
      hMrev _ _ hMg).1, hc]
    simp [weightedPairing_eq_sum, half_toReal]; norm_num
  · rw [(asymptoticVariance_eq_of_poisson hπ hB hBrev _ _ hBh).1, hc]
    simp [weightedPairing_eq_sum, half_toReal]; norm_num
  · simp [DirichletForm.weightedVariance, half_toReal]; norm_num
