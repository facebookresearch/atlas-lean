/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.EntropyKLValueIteration

/-!
# Value iteration with KL and entropy regularization: tests

* For `λ = 0`, so `β = 0`, the averaged errors are the errors themselves.
* An example with one state and one action, reward `1`, `γ = 1/2`, `λ = τ = 1` (so `β = 1/2`),
  `h₋₁ = q₀ = 0` and no errors: then `q_{k+1} = 1 + q_k / 2`, the fixed point is `Q* = 2`, the
  average `h₁ = 1/2` is given by the recursion of the first item, and the bound
  `‖h₁ - Q*‖ ≤ D₁(Q*)` of the third item holds with equality, both sides being `3/2`. With no
  errors, the fourth item gives a loss eventually below every `δ > 0`.
-/

public section

namespace CSLibExtTest.Algorithms.Lean.MDP.EntropyKLValueIterationTests

open Finset Filter Cslib.Algorithms.Lean.MarkovDecision

-- For `β = 0` the averaged errors are the errors.
example {S A : Type*} (ε : ℕ → S → A → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (1 - 0 : ℝ) • ∑ i ∈ Icc 1 j, (0 : ℝ) ^ (j - i) • ε i = ε j := by
  rw [sub_zero, one_smul, Finset.sum_eq_single j]
  · simp
  · intro i hi hij
    have : 0 < j - i := by have := (Finset.mem_Icc.1 hi).2; omega
    rw [zero_pow this.ne', zero_smul]
  · intro h
    exact absurd (Finset.mem_Icc.2 ⟨hj, le_rfl⟩) h

/-- The action values of the example: `q₀ = 0` and `q_{k+1} = 1 + q_k / 2`. -/
noncomputable def qEx : ℕ → Unit → Unit → ℝ
  | 0 => fun _ _ ↦ 0
  | k + 1 => fun _ _ ↦ 1 + qEx k () () / 2

/-- The averages of the example: `h₀ = 0` and `h_{k+1} = h_k / 2 + q_{k+1} / 2`. -/
noncomputable def hEx : ℕ → Unit → Unit → ℝ
  | 0 => fun _ _ ↦ 0
  | k + 1 => fun _ _ ↦ hEx k () () / 2 + qEx (k + 1) () () / 2

/-- The reward of the example. -/
def rEx : Unit → Unit → ℝ := fun _ _ ↦ 1

/-- The transitions of the example. -/
def PEx : Unit → Unit → Unit → ℝ := fun _ _ _ ↦ 1

/-- The starting function `h₋₁ = 0` of the example. -/
def hmEx : Unit → Unit → ℝ := fun _ _ ↦ 0

/-- The policies of the example, all equal to the only probability vector. -/
def polEx : ℕ → Unit → Unit → ℝ := fun _ _ _ ↦ 1

/-- No errors. -/
def errEx : ℕ → Unit → Unit → ℝ := fun _ _ _ ↦ 0

theorem errEx_eq (i : ℕ) : errEx i = 0 := by
  funext s a
  simp [errEx]

/-- The fixed point `Q* = 2` of the example. -/
def QEx : Unit → Unit → ℝ := fun _ _ ↦ 2

-- The norm of a constant function of the single state and the single action.
theorem norm_const (c : ℝ) : ‖(fun _ _ ↦ c : Unit → Unit → ℝ)‖ = |c| := by
  rw [pi_norm_const, pi_norm_const, Real.norm_eq_abs]

-- Log-sum-exp over the single action.
theorem logSumExp_unit (x : ℝ) : Real.logSumExp (fun _ : Unit ↦ x) = x := by
  simp [Real.logSumExp]

-- `Q* = 2` is the fixed point of the soft Bellman operator of the example.
theorem fixed : (fun s a ↦ rEx s a + 1 / 2 * ∑ y, PEx s a y *
    (1 * Real.logSumExp fun b ↦ QEx y b / 1)) = QEx := by
  funext s a
  simp only [rEx, PEx, QEx, logSumExp_unit]
  norm_num

-- The recursion of the first item gives `h₁ = 1/2`; the bound `‖h₁ - Q*‖ ≤ D₁(Q*)` of the third
-- item holds with equality, both sides being `3/2`; and with no errors the fourth item gives a
-- loss eventually below every `δ > 0`.
example (δ : ℝ) (hδ : 0 < δ) : hEx 1 () () = 1 / 2 ∧ ‖hEx 1 - QEx‖ = 3 / 2 ∧
    ‖hEx 1 - QEx‖ ≤ 3 / 2 ∧ ∀ᶠ k in (atTop : Filter ℕ), ∀ s a,
      QEx s a - (fun _ : ℕ ↦ QEx) k s a ≤ 2 * (1 / 2) * 0 / (1 - 1 / 2) ^ 2 + δ := by
  have H := entropy_kl_value_iteration rEx PEx (fun _ _ _ ↦ zero_le_one)
    (fun _ _ ↦ by simp [PEx]) (γ := 1 / 2) (lam := 1) (τ := 1) (β := 1 / 2) (by norm_num)
    (by norm_num) zero_le_one one_pos (by norm_num) hmEx qEx errEx hEx polEx
    (fun s ↦ by funext b; simp [Real.softmax, polEx])
    (fun _ s ↦ ⟨fun _ ↦ by simp [polEx], by simp [polEx], fun p hp hp1 ↦ by
      have hp' : p () = 1 := by simpa using hp1
      simp [hp', polEx]⟩)
    (fun k s a ↦ by simp [qEx, polEx, errEx, rEx, PEx]; ring)
    (by funext s a; simp [hEx, qEx, hmEx])
    (fun k ↦ by funext s a; simp only [hEx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  obtain ⟨-, hrec, -, -, hb, hlim⟩ := H
  have h1 : hEx 1 () () = 1 / 2 := by
    have := congrFun (congrFun (hrec 0) ()) ()
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this
    rw [this]
    simp [hEx, logSumExp_unit, errEx, rEx, PEx, hmEx]
    norm_num
  have h1' : hEx 1 - QEx = fun _ _ ↦ -(3 / 2) := by
    funext s a
    cases s
    cases a
    simp only [Pi.sub_apply]
    rw [h1]
    simp [QEx]
    norm_num
  refine ⟨h1, by rw [h1', norm_const]; norm_num, ?_, ?_⟩
  · refine ((hb _ fixed 1).1).trans_eq ?_
    have h0 : hEx 0 - QEx = fun _ _ ↦ -2 := by
      funext s a
      simp [hEx, QEx]
    have hT0 : hEx 0 - (fun s a ↦ rEx s a + 1 / 2 * ∑ y, PEx s a y *
        (1 * Real.logSumExp fun b ↦ hmEx y b / 1)) = fun _ _ ↦ -1 := by
      funext s a
      simp [hEx, logSumExp_unit, rEx, PEx, hmEx]
    beta_reduce
    simp only [Finset.Icc_self, Finset.sum_singleton, h0, hT0, errEx_eq, smul_zero,
      norm_zero, norm_const]
    norm_num
  · refine hlim _ fixed (fun _ ↦ QEx) (fun k ↦ ?_) 0 (fun δ' hδ' ↦ ?_) δ hδ
    · funext s a
      simp [polEx, rEx, PEx, QEx]
      norm_num
    · refine Eventually.of_forall fun j ↦ ?_
      simp only [errEx_eq, smul_zero, Finset.sum_const_zero, norm_zero]
      linarith

end CSLibExtTest.Algorithms.Lean.MDP.EntropyKLValueIterationTests
