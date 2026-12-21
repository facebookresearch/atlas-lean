/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.GeometricReturnTail
import MathlibExt.Probability.ErgodicMarkovChain

/-! # The positive-time convention on the periodic two-state chain -/

open MeasureTheory Set
open MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Probability.FiniteMarkovChainGeometricReturnTail
open scoped ENNReal Fin.NatCast

private noncomputable def swapChain : StochasticMatrix 1 where
  prob i j := if j = i + 1 then 1 else 0
  nonneg i j := by split <;> norm_num
  row_sum i := by simp

private lemma irreducible : swapChain.IsIrreducible := by
  intro i j; fin_cases i <;> fin_cases j
  · exact ⟨2, by decide, by norm_num [StochasticMatrix.matPow, swapChain, Fin.sum_univ_succ]⟩
  · exact ⟨1, by decide, by norm_num [StochasticMatrix.matPow, swapChain, Fin.sum_univ_succ]⟩
  · exact ⟨1, by decide, by norm_num [StochasticMatrix.matPow, swapChain, Fin.sum_univ_succ]⟩
  · exact ⟨2, by decide, by norm_num [StochasticMatrix.matPow, swapChain, Fin.sum_univ_succ]⟩

private abbrev X (n : ℕ) (_ : Unit) : Fin 2 := Fin.ofNat 2 n
local notation "P" => Measure.dirac ()

private lemma chain : IsFiniteMarkovChain X swapChain (⊤ : Filtration ℕ _) P := by
  refine ⟨fun _ ↦ measurable_const, fun n j ↦ ?_⟩
  change P[(fun _ : Unit ↦ if Fin.ofNat 2 (n + 1) = j then (1 : ℝ) else 0) | _] =ᵐ[P] _
  rw [condExp_of_stronglyMeasurable (Filtration.le _ n) stronglyMeasurable_const
    (integrable_const _)]
  have hs : Fin.ofNat 2 (n + 1) = Fin.ofNat 2 n + 1 := Nat.cast_add_one n
  filter_upwards with ω
  rw [hs]; simp [swapChain, X, eq_comm]

-- Starting at zero, the ordinary hitting time is zero and the positive return time is two.
-- In particular, a uniform block of length one could never satisfy the geometric bound.
example : ∃ L : ℕ, ∃ ε : ℝ, 2 ≤ L ∧ 0 < ε ∧ ε < 1 ∧
    ∀ k : ℕ, P {ω | (k * L : WithTop ℕ) < hittingAfter X {0} 1 ω} ≤
      ENNReal.ofReal ((1 - ε) ^ k) := by
  obtain ⟨L, ε, hL, hε, hε', hall⟩ := exists_uniform_geometric_return_tail.{0} swapChain irreducible
  obtain ⟨ht, _, _, _, _⟩ := hall P X ⊤ 0 chain
  refine ⟨L, ε, ?_, hε, hε', fun k ↦ (ht k).2⟩
  by_contra! hsmall
  obtain rfl : L = 1 := by omega
  have h := (ht 1).2
  have hR (ω : Unit) : (1 : WithTop ℕ) < hittingAfter X {0} 1 ω := by
    apply lt_of_not_ge; intro h
    obtain ⟨i, hi, hx⟩ := (hittingAfter_le_iff (u := X) (s := {0}) (n := 1) (i := 1) (ω := ω)).mp h
    have : i = 1 := le_antisymm hi.2 hi.1
    subst i; exact (by decide : Fin.ofNat 2 1 ≠ 0) hx
  have he : {ω : Unit | (1 : WithTop ℕ) < hittingAfter X {0} 1 ω} = univ := eq_univ_of_forall hR
  simp only [Nat.cast_one, mul_one, pow_one, he, measure_univ] at h
  exact (not_le.mpr (ENNReal.ofReal_lt_one.mpr (by linarith : 1 - ε < 1))) h
