/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.SharedDivergenceBudget
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.InformationTheory.FiniteEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for one coefficient for all prompts

Two prompts and two answers, `false` and `true`; the reward is paid for the answer `true`.

* References `1/2` and `1/100` for the answer `true`, coefficients `1/log 3` and `1/log 99`: the
  tilted policies give the answer `true` the probabilities `3/4` and `1/2`, the average reward is
  `5/8`, and one coefficient with the same average divergence does strictly better.
* The same divergence on each prompt: references `1/2`, rewards `1` and `2`, coefficients `1/log 3`
  and `2/log 3`. Both policies are `(1/4, 3/4)`, so the divergences are equal; the average reward
  `9/8` is strictly beaten by one coefficient.
* A prompt of weight `0`: a policy that differs from the tilted one only there attains the
  equality.
* A constant reward: the tilted policy is the reference, at divergence `0`.
* One prompt: the coefficient found is the coefficient of the prompt.
-/

open MeasureTheory InformationTheory Finset Real
open scoped ENNReal NNReal
open Cslib.MachineLearning.KLRegularizedReward Cslib.MachineLearning.SharedDivergenceBudget

namespace CSLibExtTest.MachineLearning.SharedDivergenceBudget

-- The law of a bit that is `true` with probability `p`.
private noncomputable def bern (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add h0 (by linarith)]
    simp)

private theorem bern_toReal (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) :
    (bern p h0 h1 b).toReal = if b then p else 1 - p := by
  rw [bern, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs <;> linarith

private theorem bern_ne_zero (p : ℝ) (h0 : 0 < p) (h1 : p < 1) (b : Bool) :
    bern p h0.le h1.le b ≠ 0 := by
  intro h
  have := bern_toReal p h0.le h1.le b
  rw [h, ENNReal.toReal_zero] at this
  split_ifs at this <;> linarith

-- Two prompts of weight `1/2`.
private noncomputable def ρ : PMF Bool := bern (1 / 2) (by norm_num) (by norm_num)

private theorem ρ_pos (x : Bool) : 0 < ρ x :=
  pos_iff_ne_zero.2 (bern_ne_zero _ (by norm_num) (by norm_num) x)

private theorem ρ_toReal (x : Bool) : (ρ x).toReal = 1 / 2 := by
  rw [ρ, bern_toReal]
  cases x <;> norm_num

-- The tilted probability of the answer `true` for a reference `q` of this answer, a reward `R` for
-- it and `0` for the other, and the coefficient `R / log m`: `q m / (1 - q + q m)`.
private theorem optimalPolicy_true (r : Bool × Bool → ℝ) (πref : Bool → PMF Bool) (x : Bool)
    (q R m : ℝ) (hq : ∀ y, (πref x y).toReal = if y then q else 1 - q)
    (hr : ∀ y, r (x, y) = if y then R else 0) (hR : R ≠ 0) (hm : 0 < m) :
    (optimalPolicy r πref (R / log m) x true).toReal = q * m / (1 - q + q * m) ∧
      (optimalPolicy r πref (R / log m) x false).toReal = (1 - q) / (1 - q + q * m) := by
  have hexp : exp (R / (R / log m)) = m := by
    rw [div_div_cancel₀ hR]
    · exact exp_log hm
  have hZ : partitionFunction r πref (R / log m) x = 1 - q + q * m := by
    simp only [partitionFunction, Fintype.sum_bool, hq, hr, ↓reduceIte, Bool.false_eq_true,
      zero_div, exp_zero, hexp]
    ring
  refine ⟨?_, ?_⟩ <;> rw [optimalPolicy_toReal, hZ, hq, hr] <;> simp [hexp]

/-! ### References `1/2` and `1/100` -/

private noncomputable def refA : Bool → PMF Bool := fun x ↦
  if x then bern (1 / 100) (by norm_num) (by norm_num) else bern (1 / 2) (by norm_num) (by norm_num)

private noncomputable def rA : Bool × Bool → ℝ := fun p ↦ if p.2 then 1 else 0

private noncomputable def bA : Bool → ℝ := fun x ↦ if x then 1 / log 99 else 1 / log 3

private theorem bA_pos (x : Bool) : 0 < bA x := by
  cases x <;> simp only [bA, Bool.false_eq_true, ↓reduceIte] <;>
    exact one_div_pos.2 (log_pos (by norm_num))

-- The tilted policies with the coefficients `bA`: `3/4` and `1/2` for the answer `true`.
private theorem policyA (x : Bool) :
    (optimalPolicy rA refA (bA x) x true).toReal = if x then 1 / 2 else 3 / 4 := by
  cases x
  · have h := (optimalPolicy_true rA refA false (1 / 2) 1 3 (fun y ↦ by
      simp only [refA, Bool.false_eq_true, ↓reduceIte, bern_toReal])
      (fun y ↦ rfl) one_ne_zero (by norm_num)).1
    simp only [bA, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [h]
    norm_num
  · have h := (optimalPolicy_true rA refA true (1 / 100) 1 99 (fun y ↦ by
      simp only [refA, ↓reduceIte, bern_toReal])
      (fun y ↦ rfl) one_ne_zero (by norm_num)).1
    simp only [bA, ↓reduceIte] at h ⊢
    rw [h]
    norm_num

-- The average reward of the per-prompt coefficients is `5/8`, and one coefficient between them
-- with the same average divergence has a strictly larger average reward.
example :
    ∑ x, (ρ x).toReal * ∑ y, (optimalPolicy rA refA (bA x) x y).toReal * rA (x, y) = 5 / 8 ∧
    ∃ β, 1 / log 99 ≤ β ∧ β ≤ 1 / log 3 ∧
      ∑ x, (ρ x).toReal * (klDiv (optimalPolicy rA refA β x).toMeasure (refA x).toMeasure).toReal =
        ∑ x, (ρ x).toReal *
          (klDiv (optimalPolicy rA refA (bA x) x).toMeasure (refA x).toMeasure).toReal ∧
      5 / 8 < ∑ x, (ρ x).toReal * ∑ y, (optimalPolicy rA refA β x y).toReal * rA (x, y) := by
  have hV : ∑ x, (ρ x).toReal * ∑ y, (optimalPolicy rA refA (bA x) x y).toReal * rA (x, y) =
      5 / 8 := by
    simp only [Fintype.sum_bool, ρ_toReal, rA, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero,
      add_zero, policyA]
    norm_num
  refine ⟨hV, ?_⟩
  have h := exists_coefficient_averageDivergence_eq ρ rA refA bA bA_pos
  simp only at h
  obtain ⟨β, -, ⟨x₁, x₂, -, -, h₁, h₂⟩, hD, -, hstrict⟩ := h
  have hlog : log 3 < log 99 := log_lt_log (by norm_num) (by norm_num)
  have hb : ∀ x, 1 / log 99 ≤ bA x ∧ bA x ≤ 1 / log 3 := by
    intro x
    cases x <;> simp only [bA, Bool.false_eq_true, ↓reduceIte] <;> constructor <;>
      first | exact le_rfl | exact one_div_le_one_div_of_le (log_pos (by norm_num)) hlog.le
  refine ⟨β, (hb x₁).1.trans h₁, h₂.trans (hb x₂).2, hD, ?_⟩
  rw [← hV]
  refine hstrict ⟨false, true, ρ_pos false, ρ_pos true, ?_, ⟨false, true, ?_⟩, ⟨false, true, ?_⟩⟩
  · simp only [bA, Bool.false_eq_true, ↓reduceIte, ne_eq, one_div, inv_inj]
    exact hlog.ne
  · simp only [refA, Bool.false_eq_true, ↓reduceIte, rA]
    exact ⟨bern_ne_zero _ (by norm_num) (by norm_num) _,
      bern_ne_zero _ (by norm_num) (by norm_num) _, by norm_num⟩
  · simp only [refA, ↓reduceIte, rA]
    exact ⟨bern_ne_zero _ (by norm_num) (by norm_num) _,
      bern_ne_zero _ (by norm_num) (by norm_num) _, by norm_num⟩

/-! ### The same divergence on each prompt -/

private noncomputable def refB : Bool → PMF Bool := fun _ ↦
  bern (1 / 2) (by norm_num) (by norm_num)

private noncomputable def rB : Bool × Bool → ℝ := fun p ↦ if p.2 then (if p.1 then 2 else 1) else 0

private noncomputable def bB : Bool → ℝ := fun x ↦ if x then 2 / log 3 else 1 / log 3

private theorem bB_pos (x : Bool) : 0 < bB x := by
  have := log_pos (by norm_num : (1 : ℝ) < 3)
  cases x <;> simp only [bB, Bool.false_eq_true, ↓reduceIte] <;> positivity

-- Both tilted policies are `(1/4, 3/4)`.
private theorem policyB (x y : Bool) :
    (optimalPolicy rB refB (bB x) x y).toReal = if y then 3 / 4 else 1 / 4 := by
  have href : ∀ y, (refB x y).toReal = if y then 1 / 2 else 1 - 1 / 2 := fun y ↦ by
    simp only [refB, bern_toReal]
  cases x
  · have h := optimalPolicy_true rB refB false (1 / 2) 1 3 href (fun y ↦ by simp [rB])
      one_ne_zero (by norm_num)
    simp only [bB, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases y <;> simp only [h.1, h.2] <;> norm_num
  · have h := optimalPolicy_true rB refB true (1 / 2) 2 3 href (fun y ↦ by simp [rB])
      two_ne_zero (by norm_num)
    simp only [bB, ↓reduceIte] at h ⊢
    cases y <;> simp only [h.1, h.2] <;> norm_num

-- The two prompts move by the same divergence, the average reward is `9/8`, and one coefficient
-- with the same average divergence does strictly better.
example :
    klDiv (optimalPolicy rB refB (bB false) false).toMeasure (refB false).toMeasure =
      klDiv (optimalPolicy rB refB (bB true) true).toMeasure (refB true).toMeasure ∧
    ∑ x, (ρ x).toReal * ∑ y, (optimalPolicy rB refB (bB x) x y).toReal * rB (x, y) = 9 / 8 ∧
    ∃ β, 0 < β ∧
      ∑ x, (ρ x).toReal * (klDiv (optimalPolicy rB refB β x).toMeasure (refB x).toMeasure).toReal =
        ∑ x, (ρ x).toReal *
          (klDiv (optimalPolicy rB refB (bB x) x).toMeasure (refB x).toMeasure).toReal ∧
      9 / 8 < ∑ x, (ρ x).toReal * ∑ y, (optimalPolicy rB refB β x y).toReal * rB (x, y) := by
  have hsame : optimalPolicy rB refB (bB false) false = optimalPolicy rB refB (bB true) true := by
    ext y
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), policyB,
      policyB]
  have hV : ∑ x, (ρ x).toReal * ∑ y, (optimalPolicy rB refB (bB x) x y).toReal * rB (x, y) =
      9 / 8 := by
    simp only [Fintype.sum_bool, ρ_toReal, rB, ↓reduceIte, Bool.false_eq_true, mul_zero,
      add_zero, policyB]
    norm_num
  refine ⟨by rw [hsame]; rfl, hV, ?_⟩
  obtain ⟨β, hβ, -, hD, -, hstrict⟩ := exists_coefficient_averageDivergence_eq ρ rB refB bB bB_pos
  refine ⟨β, hβ, hD, ?_⟩
  rw [← hV]
  have hlog := log_pos (by norm_num : (1 : ℝ) < 3)
  refine hstrict ⟨false, true, ρ_pos false, ρ_pos true, ?_, ⟨false, true, ?_⟩, ⟨false, true, ?_⟩⟩
  · simp only [bB, Bool.false_eq_true, ↓reduceIte, ne_eq]
    rw [div_eq_div_iff hlog.ne' hlog.ne']
    norm_num
  · simp only [refB, Bool.false_eq_true, ↓reduceIte, rB]
    exact ⟨bern_ne_zero _ (by norm_num) (by norm_num) _,
      bern_ne_zero _ (by norm_num) (by norm_num) _, by norm_num⟩
  · simp only [refB, ↓reduceIte, rB]
    exact ⟨bern_ne_zero _ (by norm_num) (by norm_num) _,
      bern_ne_zero _ (by norm_num) (by norm_num) _, by norm_num⟩

/-! ### A prompt of weight `0` -/

-- The prompt `false` has weight `0`.
private noncomputable def ρ₁ : PMF Bool := bern 1 zero_le_one le_rfl

-- A policy that agrees with the tilted policy on the prompt `true` but gives the answer `false` at
-- the prompt `false`, of weight `0`, attains the equality of the price of divergence.
example {β : ℝ} (hβ : 0 < β) :
    let σ : Bool → PMF Bool := fun x ↦ if x then optimalPolicy rA refA β true else PMF.pure false
    ∑ x, (ρ₁ x).toReal * ∑ y, (σ x y).toReal * rA (x, y) -
        ∑ x, (ρ₁ x).toReal * ∑ y, (optimalPolicy rA refA β x y).toReal * rA (x, y) =
      β * (∑ x, (ρ₁ x).toReal * (klDiv (σ x).toMeasure (refA x).toMeasure).toReal -
        ∑ x, (ρ₁ x).toReal *
          (klDiv (optimalPolicy rA refA β x).toMeasure (refA x).toMeasure).toReal) := by
  intro σ
  have hρ₁ : ∀ x, 0 < ρ₁ x → x = true := by
    intro x hx
    cases x
    · have h := bern_toReal 1 zero_le_one le_rfl false
      simp only [Bool.false_eq_true, ↓reduceIte, sub_self] at h
      have hpos : 0 < (ρ₁ false).toReal := ENNReal.toReal_pos hx.ne' (PMF.apply_ne_top _ _)
      rw [ρ₁, h] at hpos
      exact absurd hpos (lt_irrefl 0)
    · rfl
  have h := averageReward_sub_le_mul_averageDivergence_sub ρ₁ rA refA hβ σ (by
    intro x hx
    rw [hρ₁ x hx]
    exact InformationTheory.toMeasure_absolutelyContinuous fun y hy ↦
      (optimalPolicy_eq_zero_iff rA refA β true y).2 hy)
  simp only at h
  exact h.2.2.1.2 fun x hx ↦ by rw [hρ₁ x hx]; rfl

/-! ### A constant reward -/

-- With a constant reward the tilted policy is the reference, at divergence `0`.
example (c β : ℝ) (x : Bool) :
    optimalPolicy (fun _ ↦ c) refA β x = refA x ∧
      klDiv (optimalPolicy (fun _ ↦ c) refA β x).toMeasure (refA x).toMeasure = 0 := by
  have h : optimalPolicy (fun _ ↦ c) refA β x = refA x := by
    ext y
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      optimalPolicy_toReal]
    have hZ : partitionFunction (fun _ ↦ c) refA β x = exp (c / β) := by
      have h1 : ∑ y, (refA x y).toReal = 1 := by
        have h := (refA x).tsum_coe
        rw [tsum_fintype] at h
        rw [← ENNReal.toReal_sum fun y _ ↦ PMF.apply_ne_top _ _, h, ENNReal.toReal_one]
      simp only [partitionFunction, ← sum_mul, h1, one_mul]
    rw [hZ, mul_div_assoc, div_self (exp_pos _).ne', mul_one]
  exact ⟨h, by rw [h, klDiv_self]⟩

/-! ### One prompt -/

-- The reward of the answer `true` for one prompt.
private noncomputable def rU : Unit × Bool → ℝ := fun p ↦ if p.2 then 1 else 0

-- With one prompt, the coefficient found is the coefficient of the prompt.
example (b : Unit → ℝ) (hb : ∀ x, 0 < b x) :
    ∃ β, β = b () ∧
      (klDiv (optimalPolicy rU (fun _ ↦ refA true) β ()).toMeasure (refA true).toMeasure).toReal
        = (klDiv (optimalPolicy rU (fun _ ↦ refA true) (b ()) ()).toMeasure
            (refA true).toMeasure).toReal := by
  obtain ⟨β, -, ⟨x₁, x₂, -, -, h₁, h₂⟩, hD, -⟩ :=
    exists_coefficient_averageDivergence_eq (PMF.pure ()) rU (fun _ ↦ refA true) b hb
  have hβ : β = b () := le_antisymm h₂ h₁
  exact ⟨β, hβ, by rw [hβ]⟩

end CSLibExtTest.MachineLearning.SharedDivergenceBudget
