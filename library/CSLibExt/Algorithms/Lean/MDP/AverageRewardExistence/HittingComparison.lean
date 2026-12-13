/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.Diameter

-- Hitting-time comparison for subsolutions of the stopped unit-reward operator.

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.MDP

open Filter Finset Matrix Topology
open scoped Matrix ENNReal

universe u

/-- Subsolution bound for a finite stochastic MDP: a pointwise nonnegative vector below the stopped
unit-reward policy Bellman operator lies below the actual expected hitting time. -/
theorem ofReal_le_expectedHittingTime_of_subsolution
    {S A : Type u} [Fintype S] [DecidableEq S] [Fintype A]
    (M : MDP S A ℝ) (hM : M.Stochastic) (π : S → A) (t s : S) (W : S → ℝ)
    (hWnn : ∀ x, 0 ≤ W x)
    (hWsub : W ≤ policyBellman (M.stopAt t) 1 π W) :
    ENNReal.ofReal (W s) ≤ M.expectedHittingTime hM π s t := by
  classical
  let N := M.stopAt t
  let K := transitionMatrix N π
  let F := policyBellman N 1 π
  have hNsub : N.Substochastic := stopAt_substochastic M hM t
  have hKnn : ∀ n x y, 0 ≤ ((K ^ n) x y) := fun n =>
    (transitionMatrix_pow_nonneg_and_sum_le hNsub π n).1
  have hFmono : Monotone F := by
    intro a b hab s
    change policyBellman N 1 π a s ≤ policyBellman N 1 π b s
    have ha := policyBellman_one_eq (M := N) π a
    have hb := policyBellman_one_eq (M := N) π b
    rw [ha, hb]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    apply add_le_add _ _
    · exact le_rfl
    · apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (hab y) (hNsub.1 s (π s) y)
  have hIter : ∀ n, W ≤ (F^[n]) W := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      calc W ≤ F W := hWsub
        _ ≤ F ((F^[n]) W) := hFmono ih
        _ = (F^[n + 1]) W := (Function.iterate_succ_apply' F n W).symm
  have hSub : ∀ n, (F^[n]) W - (F^[n]) 0 = (K ^ n) *ᵥ (W - 0) := fun n =>
    policyBellman_iterate_sub (M := N) π n W 0
  have hZero : ∀ n, (F^[n]) 0
      = ∑ k ∈ Finset.range n, (K ^ k) *ᵥ (fun x => N.reward x (π x)) := fun n =>
    policyBellman_iterate_zero (M := N) π n
  have hRew : (fun x => N.reward x (π x)) = 1 := rfl
  let C : ℝ := ∑ x, W x
  have hWC : ∀ x, W x ≤ C := by
    intro x
    have h := Finset.single_le_sum (f := W) (fun y _ => hWnn y)
      (Finset.mem_univ x)
    simpa only [C] using h
  have hPoint : ∀ n, W s ≤ (∑ k ∈ Finset.range n, ∑ y, ((K ^ k) s y))
      + (((K ^ n) *ᵥ W) s) := by
    intro n
    have h1 : W s ≤ ((F^[n]) W) s := hIter n s
    have h2 : ((F^[n]) W) s = (((F^[n]) W - (F^[n]) 0) s) + (((F^[n]) 0) s) := by
      simp [Pi.sub_apply]
    rw [h2] at h1
    have h3 : (((F^[n]) W - (F^[n]) 0) s) = (((K ^ n) *ᵥ W) s) := by
      have h := congrFun (hSub n) s
      simp only [Pi.sub_apply] at h
      simpa [sub_zero] using h
    have h4 : (((F^[n]) 0) s) = ∑ k ∈ Finset.range n, ∑ y, ((K ^ k) s y) := by
      rw [hZero n, hRew]
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.one_apply,
        mul_one]
    rw [h3, h4] at h1
    linarith
  have hRowNn : ∀ n, 0 ≤ (∑ y, ((K ^ n) s y)) :=
    fun n => Finset.sum_nonneg (fun y _ => hKnn n s y)
  have hRes : ∀ n, (((K ^ n) *ᵥ W) s) ≤ (∑ y, ((K ^ n) s y)) * C := by
    intro n
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro y _
    exact mul_le_mul_of_nonneg_left (hWC y) (hKnn n s y)
  have hWbound : ∀ n, W s ≤ (∑ k ∈ Finset.range n, ∑ y, ((K ^ k) s y))
      + (∑ y, ((K ^ n) s y)) * C := fun n =>
    le_trans (hPoint n) (by linarith [hRes n])
  have hEdef : M.expectedHittingTime hM π s t
      = ∑' k, hittingTimeTail M hM π s t k := rfl
  by_cases hEtop : M.expectedHittingTime hM π s t = ⊤
  · rw [hEtop]
    exact le_top
  · have hTail : ∀ k, hittingTimeTail M hM π s t k
        = ENNReal.ofReal (∑ y, ((K ^ k) s y)) := fun k =>
      hittingTimeTail_eq_ofReal M hM π s t k
    have hPart : ∀ n, ENNReal.ofReal (∑ k ∈ Finset.range n, ∑ y, ((K ^ k) s y))
        ≤ M.expectedHittingTime hM π s t := by
      intro n
      rw [ENNReal.ofReal_sum_of_nonneg
        (fun k _ => Finset.sum_nonneg (fun y _ => hKnn k s y))]
      rw [hEdef]
      calc ∑ k ∈ Finset.range n, ENNReal.ofReal (∑ y, ((K ^ k) s y))
          = ∑ k ∈ Finset.range n, hittingTimeTail M hM π s t k := by
            simp [hTail]
        _ ≤ ∑' k, hittingTimeTail M hM π s t k :=
            sum_le_tsum (Finset.range n)
    have hPartReal : ∀ n, (∑ k ∈ Finset.range n, ∑ y, ((K ^ k) s y))
        ≤ (M.expectedHittingTime hM π s t).toReal := fun n =>
      (ENNReal.ofReal_le_iff_le_toReal hEtop).mp (hPart n)
    have hTail0 : Tendsto (hittingTimeTail M hM π s t) atTop (𝓝 0) :=
      (expectedHittingTime_lt_top_iff M hM π s t).mp
        (lt_top_iff_ne_top.mpr hEtop)
    have hRowTend : Tendsto (fun n => (∑ y, ((K ^ n) s y))) atTop (𝓝 0) := by
      have hto : Tendsto (fun n => (hittingTimeTail M hM π s t n).toReal)
          atTop (𝓝 (0 : ℝ)) :=
        (ENNReal.tendsto_toReal (by simp)).comp hTail0
      simpa [hTail, ENNReal.toReal_ofReal, hRowNn] using hto
    have hErrTend : Tendsto (fun n => (∑ y, ((K ^ n) s y)) * C)
        atTop (𝓝 (0 * C)) :=
      hRowTend.mul_const C
    rw [zero_mul] at hErrTend
    have hWbound2 : ∀ n, W s
        ≤ (M.expectedHittingTime hM π s t).toReal + (∑ y, ((K ^ n) s y)) * C :=
      fun n => le_trans (hWbound n)
        (add_le_add (hPartReal n)
          (le_refl (((∑ y, ((K ^ n) s y)) * C) : ℝ)))
    have hLimTend : Tendsto
        (fun n => (M.expectedHittingTime hM π s t).toReal
          + (∑ y, ((K ^ n) s y)) * C) atTop
        (𝓝 (M.expectedHittingTime hM π s t).toReal) := by
      simpa using hErrTend.const_add _
    have hLim : W s ≤ (M.expectedHittingTime hM π s t).toReal :=
      ge_of_tendsto hLimTend (Filter.Eventually.of_forall hWbound2)
    exact (ENNReal.ofReal_le_iff_le_toReal hEtop).mpr hLim

end Cslib.Algorithms.Lean.MarkovDecision.MDP
