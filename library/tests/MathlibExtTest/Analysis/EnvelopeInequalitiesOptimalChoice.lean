/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.EnvelopeInequalitiesOptimalChoice
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tests for the envelope inequalities at an optimal choice

For `F (x, t) = t * x - x ^ 2` over the choice set `Set.univ`, the value function is
`t ↦ t ^ 2 / 4`, attained at `x = t / 2`. At `t = 1 / 2` the optimal choice is `1 / 4` with
partial derivative `1 / 4`, and the left, right and two-sided conclusions of
`MathlibExt.Envelope.envelope_inequalities_at_optimal_choice` hold with value `1 / 4`.
Endpoint tests exercise each one-sided conclusion alone: the left inequality at `t = 1`
(optimal choice `1 / 2`, value `1 / 2`) and the right inequality at `t = 0`
(optimal choice `0`, value `0`). A kink test on the two-point choice set `{0, 1}` with
`G (x, t) = x * (t - 1 / 2)` gives `V t = max 0 (t - 1 / 2)`; at `t = 1 / 2` with optimal
choice `1`, the left derivative `0` is strictly below `ft = 1`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.EnvelopeInequalitiesOptimalChoice

open _root_.MathlibExt.Envelope

/-- Quadratic test objective `F (x, t) = t * x - x ^ 2`. -/
noncomputable def F : ℝ × ℝ → ℝ := fun z => z.2 * z.1 - z.1 ^ 2

/-- Test maximizer `xstar t = t / 2`. -/
noncomputable def xstar : ℝ → ℝ := fun t => t / 2

/-- `xstar t` maximizes `F (·, t)` over `Set.univ`. -/
theorem isMaxOn_test (t : ℝ) : IsMaxOn (fun x => F (x, t)) Set.univ (xstar t) := by
  rw [isMaxOn_iff]
  intro x _
  change t * x - x ^ 2 ≤ t * (t / 2) - (t / 2) ^ 2
  have h := sq_nonneg (x - t / 2)
  linarith

/-- The value function is `t ↦ t ^ 2 / 4`. -/
theorem valueFunction_test (t : ℝ) : valueFunction F Set.univ t = t ^ 2 / 4 := by
  rw [valueFunction_eq_of_isMaxOn (Set.mem_univ _) (isMaxOn_test t)]
  change t * (t / 2) - (t / 2) ^ 2 = t ^ 2 / 4
  ring

/-- Each fibre over `[0, 1]` is bounded above, by its maximum. -/
theorem hbdd_test : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    BddAbove ((fun x => F (x, t)) '' Set.univ) := by
  intro t _
  refine ⟨F (xstar t, t), fun y hy => ?_⟩
  obtain ⟨x, _, rfl⟩ := hy
  change F (x, t) ≤ F (xstar t, t)
  exact isMaxOn_iff.mp (isMaxOn_test t) x (Set.mem_univ x)

/-- At `t = 1 / 2` the choice `1 / 4` attains the supremum. -/
theorem hopt_test : F (1 / 4, 1 / 2) = valueFunction F Set.univ (1 / 2) := by
  rw [valueFunction_test]
  change (1 / 2 : ℝ) * (1 / 4) - (1 / 4) ^ 2 = (1 / 2) ^ 2 / 4
  norm_num

/-- The partial derivative at the optimal choice is `1 / 4`. -/
theorem hft_test :
    HasDerivWithinAt (fun s : ℝ => F (1 / 4, s)) (1 / 4) (Set.Icc 0 1) (1 / 2) := by
  have hsub : HasDerivAt (fun s : ℝ => s * (1 / 4) - (1 / 4) ^ 2) (1 / 4) (1 / 2) := by
    have hid : HasDerivAt (fun s : ℝ => s) 1 (1 / 2) := hasDerivAt_id _
    have h := (hid.mul_const (1 / 4 : ℝ)).sub_const ((1 / 4 : ℝ) ^ 2)
    simpa using h
  have hfun : (fun s : ℝ => F (1 / 4, s)) = fun s => s * (1 / 4) - (1 / 4) ^ 2 := rfl
  rw [hfun]
  exact hsub.hasDerivWithinAt

/-- The value function has derivative `1 / 4` at `t = 1 / 2`. -/
theorem hV_test : HasDerivAt (valueFunction F Set.univ) (1 / 4) (1 / 2) := by
  have heq : valueFunction F Set.univ = fun t => t ^ 2 / 4 := funext valueFunction_test
  rw [heq]
  have h := (hasDerivAt_pow 2 (1 / 2 : ℝ)).div_const (4 : ℝ)
  convert h using 2
  norm_num

/-- Left inequality at `t = 1 / 2`: the left derivative `1 / 4` is at most `ft`. -/
theorem left_inequality_test : (1 / 4 : ℝ) ≤ 1 / 4 :=
  (envelope_inequalities_at_optimal_choice F Set.univ Set.univ_nonempty hbdd_test (1 / 2)
    ⟨by norm_num, by norm_num⟩ (1 / 4) (Set.mem_univ _) hopt_test (1 / 4)
    hft_test).1 (1 / 4) (by norm_num) hV_test.hasDerivWithinAt

/-- Right inequality at `t = 1 / 2`: `ft` is at most the right derivative `1 / 4`. -/
theorem right_inequality_test : (1 / 4 : ℝ) ≤ 1 / 4 :=
  (envelope_inequalities_at_optimal_choice F Set.univ Set.univ_nonempty hbdd_test (1 / 2)
    ⟨by norm_num, by norm_num⟩ (1 / 4) (Set.mem_univ _) hopt_test (1 / 4)
    hft_test).2.1 (1 / 4) (by norm_num) hV_test.hasDerivWithinAt

/-- Two-sided equality at `t = 1 / 2`: the derivative `1 / 4` equals `ft`. -/
theorem deriv_equality_test : (1 / 4 : ℝ) = 1 / 4 :=
  (envelope_inequalities_at_optimal_choice F Set.univ Set.univ_nonempty hbdd_test (1 / 2)
    ⟨by norm_num, by norm_num⟩ (1 / 4) (Set.mem_univ _) hopt_test (1 / 4)
    hft_test).2.2 (1 / 4) (by norm_num) (by norm_num) hV_test.hasDerivWithinAt

/-- At `t = 1` the choice `1 / 2` attains the supremum. -/
theorem hopt_right_endpoint : F (1 / 2, 1) = valueFunction F Set.univ 1 := by
  rw [valueFunction_test]
  change (1 : ℝ) * (1 / 2) - (1 / 2) ^ 2 = (1 : ℝ) ^ 2 / 4
  norm_num

/-- The partial derivative at the optimal choice `1 / 2` is `1 / 2` at `t = 1`. -/
theorem hft_right_endpoint :
    HasDerivWithinAt (fun s : ℝ => F (1 / 2, s)) (1 / 2) (Set.Icc 0 1) 1 := by
  have hsub : HasDerivAt (fun s : ℝ => s * (1 / 2) - (1 / 2) ^ 2) (1 / 2) 1 := by
    have hid : HasDerivAt (fun s : ℝ => s) 1 1 := hasDerivAt_id _
    have h := (hid.mul_const (1 / 2 : ℝ)).sub_const ((1 / 2 : ℝ) ^ 2)
    simpa using h
  have hfun : (fun s : ℝ => F (1 / 2, s)) = fun s => s * (1 / 2) - (1 / 2) ^ 2 := rfl
  rw [hfun]
  exact hsub.hasDerivWithinAt

/-- The value function has derivative `1 / 2` at `t = 1`. -/
theorem hV_right_endpoint : HasDerivAt (valueFunction F Set.univ) (1 / 2) 1 := by
  have heq : valueFunction F Set.univ = fun t => t ^ 2 / 4 := funext valueFunction_test
  rw [heq]
  have h := (hasDerivAt_pow 2 (1 : ℝ)).div_const (4 : ℝ)
  convert h using 1
  norm_num

/-- Left inequality at the endpoint `t = 1`: the left derivative `1 / 2` is at most `ft`.
Here only the one-sided conclusion applies. -/
theorem left_inequality_right_endpoint : (1 / 2 : ℝ) ≤ 1 / 2 :=
  (envelope_inequalities_at_optimal_choice F Set.univ Set.univ_nonempty hbdd_test 1
    ⟨by norm_num, by norm_num⟩ (1 / 2) (Set.mem_univ _) hopt_right_endpoint (1 / 2)
    hft_right_endpoint).1 (1 / 2) (by norm_num) hV_right_endpoint.hasDerivWithinAt

/-- At `t = 0` the choice `0` attains the supremum. -/
theorem hopt_left_endpoint : F (0, 0) = valueFunction F Set.univ 0 := by
  rw [valueFunction_test]
  change (0 : ℝ) * 0 - 0 ^ 2 = (0 : ℝ) ^ 2 / 4
  norm_num

/-- The partial derivative at the optimal choice `0` is `0` at `t = 0`. -/
theorem hft_left_endpoint :
    HasDerivWithinAt (fun s : ℝ => F (0, s)) 0 (Set.Icc 0 1) 0 := by
  have hsub : HasDerivAt (fun s : ℝ => s * (0 : ℝ) - (0 : ℝ) ^ 2) 0 0 := by
    have hid : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id _
    have h := (hid.mul_const (0 : ℝ)).sub_const ((0 : ℝ) ^ 2)
    simpa using h
  have hfun : (fun s : ℝ => F (0, s)) = fun s => s * 0 - 0 ^ 2 := rfl
  rw [hfun]
  exact hsub.hasDerivWithinAt

/-- The value function has derivative `0` at `t = 0`. -/
theorem hV_left_endpoint : HasDerivAt (valueFunction F Set.univ) 0 0 := by
  have heq : valueFunction F Set.univ = fun t => t ^ 2 / 4 := funext valueFunction_test
  rw [heq]
  have h := (hasDerivAt_pow 2 (0 : ℝ)).div_const (4 : ℝ)
  convert h using 2
  norm_num

/-- Right inequality at the endpoint `t = 0`: `ft` is at most the right derivative `0`.
Here only the one-sided conclusion applies. -/
theorem right_inequality_left_endpoint : (0 : ℝ) ≤ 0 :=
  (envelope_inequalities_at_optimal_choice F Set.univ Set.univ_nonempty hbdd_test 0
    ⟨by norm_num, by norm_num⟩ 0 (Set.mem_univ _) hopt_left_endpoint 0
    hft_left_endpoint).2.1 0 (by norm_num) hV_left_endpoint.hasDerivWithinAt

/-- Two-point choice set for the kink test. -/
def Ukink : Set ℝ := {0, 1}

/-- Kink test objective `G (x, t) = x * (t - 1 / 2)`. -/
noncomputable def G : ℝ × ℝ → ℝ := fun z => z.1 * (z.2 - 1 / 2)

/-- The fibre over `t` is the pair `{0, t - 1 / 2}`. -/
theorem image_kink (t : ℝ) : (fun x => G (x, t)) '' Ukink = {0, t - 1 / 2} := by
  have h0 : G (0, t) = 0 := by
    change (0 : ℝ) * (t - 1 / 2) = 0
    exact zero_mul _
  have h1 : G (1, t) = t - 1 / 2 := by
    change (1 : ℝ) * (t - 1 / 2) = _
    exact one_mul _
  show (fun x => G (x, t)) '' ({0, 1} : Set ℝ) = _
  rw [Set.image_insert_eq, Set.image_singleton, h0, h1]

/-- The value is the maximum of the two fibres. -/
theorem isGreatest_kink (t : ℝ) :
    IsGreatest ((fun x => G (x, t)) '' Ukink) (max 0 (t - 1 / 2)) := by
  rw [image_kink t]
  constructor
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases le_total (0 : ℝ) (t - 1 / 2) with h | h
    · exact Or.inr (max_eq_right h)
    · exact Or.inl (max_eq_left h)
  · intro b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- The value function is `t ↦ max 0 (t - 1 / 2)`. -/
theorem valueFunction_kink (t : ℝ) :
    valueFunction G Ukink t = max 0 (t - 1 / 2) := by
  show sSup ((fun x => G (x, t)) '' Ukink) = _
  exact (isGreatest_kink t).csSup_eq

/-- Each fibre over `[0, 1]` is bounded above. -/
theorem hbdd_kink : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    BddAbove ((fun x => G (x, t)) '' Ukink) := by
  intro t _
  exact ⟨_, (isGreatest_kink t).2⟩

/-- `Ukink` is nonempty. -/
theorem hU_kink : Ukink.Nonempty := by
  refine ⟨0, ?_⟩
  show (0 : ℝ) ∈ ({0, 1} : Set ℝ)
  simp

/-- `1 ∈ Ukink`. -/
theorem hxU_kink : (1 : ℝ) ∈ Ukink := by
  show (1 : ℝ) ∈ ({0, 1} : Set ℝ)
  simp

/-- The value at the kink is `0`. -/
theorem valueFunction_kink_half : valueFunction G Ukink (1 / 2) = 0 := by
  rw [valueFunction_kink]
  exact max_eq_left (by norm_num)

/-- At `t = 1 / 2` the choice `1` attains the supremum. -/
theorem hopt_kink : G (1, 1 / 2) = valueFunction G Ukink (1 / 2) := by
  have hG : G (1, 1 / 2) = 0 := by
    change (1 : ℝ) * (1 / 2 - 1 / 2) = 0
    norm_num
  rw [hG, valueFunction_kink_half]

/-- The partial derivative at the optimal choice `1` is `1`. -/
theorem hft_kink :
    HasDerivWithinAt (fun s : ℝ => G (1, s)) 1 (Set.Icc 0 1) (1 / 2) := by
  have hsub : HasDerivAt (fun s : ℝ => (1 : ℝ) * (s - 1 / 2)) 1 (1 / 2) := by
    have hid : HasDerivAt (fun s : ℝ => s) 1 (1 / 2) := hasDerivAt_id _
    have h := (hid.sub_const (1 / 2 : ℝ)).const_mul (1 : ℝ)
    simpa using h
  have hfun : (fun s : ℝ => G (1, s)) = fun s => 1 * (s - 1 / 2) := rfl
  rw [hfun]
  exact hsub.hasDerivWithinAt

/-- The value function has left derivative `0` at the kink `t = 1 / 2`. -/
theorem hV_kink_left :
    HasDerivWithinAt (valueFunction G Ukink) 0 (Set.Icc 0 (1 / 2)) (1 / 2) := by
  have h0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Icc 0 (1 / 2)) (1 / 2) :=
    hasDerivWithinAt_const _ _ _
  apply h0.congr_of_eventuallyEq_of_mem _ ⟨by norm_num, by norm_num⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Set.mem_Icc] at hs
  rw [valueFunction_kink]
  exact max_eq_left (by linarith)

/-- Left inequality at the kink `t = 1 / 2`: the left derivative `0` is strictly below
`ft = 1`. Here `V` is not differentiable, so only the one-sided conclusion applies. -/
theorem left_inequality_kink : (0 : ℝ) ≤ 1 :=
  (envelope_inequalities_at_optimal_choice G Ukink hU_kink hbdd_kink (1 / 2)
    ⟨by norm_num, by norm_num⟩ 1 hxU_kink hopt_kink 1
    hft_kink).1 0 (by norm_num) hV_kink_left

end MathlibExtTest.Analysis.EnvelopeInequalitiesOptimalChoice
