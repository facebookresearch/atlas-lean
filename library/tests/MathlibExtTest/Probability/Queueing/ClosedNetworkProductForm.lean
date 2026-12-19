/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.ClosedNetworkProductForm
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.ErgodicMarkovChain

/-! # Global balance without detailed balance in a three-station ring -/

open ProbabilityTheory Matrix
open scoped Sym

private noncomputable def ringRouting : StochasticMatrix 2 where
  prob i j := if j = i + 1 then 1 else 0
  nonneg i j := by split <;> norm_num
  row_sum i := by simp

private lemma traffic : (1 : Fin 3 → ℝ) ᵥ* of ringRouting.prob = 1 := by
  funext j
  simp only [vecMul, dotProduct, Pi.one_apply, of_apply, ringRouting, one_mul]
  have h (i : Fin 3) : j = i + 1 ↔ i = j - 1 := by rw [eq_comm, eq_sub_iff_add_eq]
  simp [h]

-- Every configuration has the same invariant probability. Across the displayed edge the
-- forward rate is 1 (even if other customers are also at 0), whereas the reverse rate is 0.
example (k : ℕ) (z : Sym (Fin 3) k) :
    let Q := ringRouting.closedNetworkGenerator (fun _ ↦ 1) k
    let π := fun _ : Sym (Fin 3) (k + 1) ↦ (1 : ℝ) / Fintype.card (Sym (Fin 3) (k + 1))
    (∀ t : ℝ, 0 ≤ t → π ᵥ* ctmcTransition Q t = π) ∧ ¬IsDetailedBalance π Q := by
  intro Q π
  have h := ringRouting.closed_network_product_form k (Λ := 1) (μ := fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) traffic
  obtain ⟨_, _, hp, _, _, hs, _⟩ := h
  simp only [Pi.one_apply, div_one, one_pow, Finset.prod_const_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at hs hp
  refine ⟨hs, fun hdb ↦ ?_⟩
  have h01 := ringRouting.closedNetworkGenerator_transfer (fun _ ↦ 1) z
    (i := 0) (j := 1) (by decide)
  have h10 := ringRouting.closedNetworkGenerator_transfer (fun _ ↦ 1) z
    (i := 1) (j := 0) (by decide)
  change Q (0 ::ₛ z) (1 ::ₛ z) = _ at h01
  change Q (1 ::ₛ z) (0 ::ₛ z) = _ at h10
  have hbalance := hdb (0 ::ₛ z) (1 ::ₛ z)
  rw [h01, h10] at hbalance
  norm_num [ringRouting] at hbalance
  exact (hp (0 ::ₛ z)).ne' hbalance

-- When all completions return to their own stations, none changes the queue-length vector.
example (m k : ℕ) (μ : Fin (m + 1) → ℝ) :
    (StochasticMatrix.identity m).closedNetworkGenerator μ k = 0 := by
  have he : of (StochasticMatrix.identity m).prob = (1 : Matrix _ _ ℝ) := by
    ext i j; rfl
  simp [StochasticMatrix.closedNetworkGenerator, he]
