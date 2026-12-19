/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MultipleAccessCapacity
import Mathlib.Data.Fin.Tuple.Basic

/-! # Operational two-user MAC tests -/

namespace InformationTheory

open Filter
open scoped BigOperators ENNReal

-- Neither sender may have an infinite input alphabet, even if the channel ignores its inputs.
#check_failure macBlockAchievableRates (fun _ : ℕ × Unit => PMF.pure ()) 1 0
#check_failure macBlockAchievableRates (fun _ : Unit × ℕ => PMF.pure ()) 1 0
#check_failure macCapacityRegion (fun _ : ℕ × Unit => PMF.pure ())
#check_failure macCapacityRegion (fun _ : Unit × ℕ => PMF.pure ())

private noncomputable def noiseless : (Fin 2 × Fin 2) → PMF (Fin 2 × Fin 2) := PMF.pure

private def noiselessCode : MACCode (Fin 2) (Fin 2) (Fin 2 × Fin 2) 1 2 2 where
  blocklength_pos := by decide
  messages₁_pos := by decide
  messages₂_pos := by decide
  encode₁ a _ := a
  encode₂ b _ := b
  decode y := y 0

-- Each of the four one-letter output words is decoded to its unique generating pair.
private theorem noiseless_error : noiselessCode.averageError noiseless = 0 := by
  rw [MACCode.averageError_eq_one_sub]
  norm_num [noiselessCode, noiseless, Fin.prod_univ_one, Fintype.card_fun]

private theorem noiseless_full_rate : (1, 1) ∈ macBlockAchievableRates noiseless 1 0 := by
  refine mem_macBlockAchievableRates_iff.mpr ⟨by norm_num, by norm_num, 2, 2, noiselessCode,
    by norm_num, by norm_num, noiseless_error.le⟩

-- The same code meets the requirements at the noninteger rate pair (1/2, 0).
example : (1 / 2, 0) ∈ macBlockAchievableRates noiseless 1 0 := by
  refine mem_macBlockAchievableRates_iff.mpr ⟨by norm_num, by norm_num, 2, 2, noiselessCode,
    ?_, by norm_num, noiseless_error.le⟩
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)

-- Client use of downward closure.
example : (0, 1 / 2) ∈ macBlockAchievableRates noiseless 1 0 :=
  macBlockAchievableRates_downward noiseless_full_rate (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

example : (-1, 0) ∉ macBlockAchievableRates noiseless 1 0 := by
  intro h
  have := (mem_macBlockAchievableRates_iff.mp h).1
  norm_num at this

example : (0, 0) ∉ macBlockAchievableRates noiseless 0 1 := by
  intro h
  obtain ⟨_, _, _, _, c, _, _, _⟩ := mem_macBlockAchievableRates_iff.mp h
  exact (Nat.lt_irrefl 0) c.blocklength_pos

private noncomputable def lossy : Unit × Fin 2 → PMF (Fin 2) := fun ab =>
  if ab.2 = 0 then PMF.pure 0 else PMF.ofFintype (fun _ => 1 / 2) (by
    simp [ENNReal.mul_inv_cancel])

private def lossyCode : MACCode Unit (Fin 2) (Fin 2) 2 1 2 where
  blocklength_pos := by decide
  messages₁_pos := by decide
  messages₂_pos := by decide
  encode₁ _ _ := ()
  encode₂ b _ := b
  decode y := (0, if y 0 = 1 ∧ y 1 = 1 then 1 else 0)

-- On message 0 there is no error. On message 1, success requires two independent 1s,
-- a probability of 1/4, so the average error is (0 + 3/4) / 2.
example : lossyCode.averageError lossy = 3 / 8 := by
  rw [MACCode.averageError_eq_one_sub]
  have hsum (f : (Fin 2 → Fin 2) → ℝ) :
      (∑ y, f y) = ∑ p : Fin 2 × Fin 2, f ((piFinTwoEquiv fun _ => Fin 2).symm p) :=
    (Equiv.sum_comp (piFinTwoEquiv fun _ => Fin 2).symm f).symm
  rw [hsum, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two, Fin.prod_univ_two, piFinTwoEquiv, lossyCode, lossy,
    PMF.ofFintype_apply, PMF.pure_apply]

private noncomputable def constant : Fin 2 × Fin 2 → PMF Unit := fun _ => PMF.pure ()

-- There is one output word and the decoder chooses exactly one pair on it. For every positive
-- length the success probability is exactly the reciprocal of the number of pairs.
private theorem constant_error {n M₁ M₂ : ℕ} (c : MACCode (Fin 2) (Fin 2) Unit n M₁ M₂) :
    c.averageError constant = 1 - 1 / ((M₁ : ℝ) * M₂) := by
  rw [MACCode.averageError_eq_one_sub]
  simp [constant]

private def constantCode {n M₁ M₂ : ℕ} (hn : 0 < n) (h₁ : 0 < M₁) (h₂ : 0 < M₂) :
    MACCode (Fin 2) (Fin 2) Unit n M₁ M₂ where
  blocklength_pos := hn
  messages₁_pos := h₁
  messages₂_pos := h₂
  encode₁ _ _ := 0
  encode₂ _ _ := 0
  decode _ := (⟨0, h₁⟩, ⟨0, h₂⟩)

-- Three of four pairs err, and equality at the error budget is allowed.
example : (1, 1) ∈ macBlockAchievableRates constant 1 (3 / 4) := by
  refine mem_macBlockAchievableRates_iff.mpr ⟨by norm_num, by norm_num, 2, 2,
    constantCode (by decide) (by decide) (by decide), by norm_num, by norm_num, ?_⟩
  rw [constant_error]
  norm_num

-- Two messages from each sender are necessary at (1, 1), independently of how the encoders
-- and decoder are chosen, so allowing only 1/2 error cannot suffice.
example : (1, 1) ∉ macBlockAchievableRates constant 1 (1 / 2) := by
  intro h
  obtain ⟨_, _, M₁, M₂, c, h₁, h₂, he⟩ := mem_macBlockAchievableRates_iff.mp h
  have h₁' : (2 : ℝ) ≤ M₁ := by simpa using h₁
  have h₂' : (2 : ℝ) ≤ M₂ := by simpa using h₂
  have hsize : (4 : ℝ) ≤ (M₁ : ℝ) * M₂ := by
    calc
      (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ (M₁ : ℝ) * M₂ := mul_le_mul h₁' h₂' (by norm_num) (Nat.cast_nonneg M₁)
  have hsuccess : (1 : ℝ) / ((M₁ : ℝ) * M₂) ≤ 1 / 4 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [constant_error] at he
  linarith

private theorem quarter_only_zero {n : ℕ} {r : ℝ × ℝ}
    (h : r ∈ macBlockAchievableRates constant n (1 / 4)) : r = (0, 0) := by
  obtain ⟨hr₁, hr₂, M₁, M₂, c, h₁, h₂, he⟩ := mem_macBlockAchievableRates_iff.mp h
  rw [constant_error] at he
  have hM₁ : (0 : ℝ) < M₁ := by exact_mod_cast c.messages₁_pos
  have hM₂ : (0 : ℝ) < M₂ := by exact_mod_cast c.messages₂_pos
  have hsuccess : (1 : ℝ) / 2 < 1 / ((M₁ : ℝ) * M₂) := by linarith
  have hsize : (M₁ : ℝ) * M₂ < 2 := by
    have := (lt_div_iff₀ (mul_pos hM₁ hM₂)).mp hsuccess
    linarith
  have hNat : M₁ * M₂ < 2 := by exact_mod_cast hsize
  have hOne : M₁ * M₂ = 1 := by
    have := Nat.mul_pos c.messages₁_pos c.messages₂_pos
    omega
  have h₁one := Nat.eq_one_of_mul_eq_one_right hOne
  have h₂one := Nat.eq_one_of_mul_eq_one_left hOne
  subst M₁ M₂
  have hn : (0 : ℝ) < n := by exact_mod_cast c.blocklength_pos
  have zero_of_rate {x : ℝ} (hx : 0 ≤ x) (hbound : (2 : ℝ) ^ ((n : ℝ) * x) ≤ 1) : x = 0 :=
    hx.antisymm' (le_of_not_gt fun hpos =>
      (Real.one_lt_rpow (by norm_num) (mul_pos hn hpos)).not_ge hbound)
  exact Prod.ext (zero_of_rate hr₁ (by simpa using h₁)) (zero_of_rate hr₂ (by simpa using h₂))

-- One message per sender gives zero error for all positive lengths, and hence for all
-- sufficiently large lengths at each strictly positive error tolerance.
example : (0, 0) ∈ macCapacityRegion constant := by
  refine mem_macCapacityRegion_iff.mpr fun ε hε => subset_closure ?_
  refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
  refine mem_macBlockAchievableRates_iff.mpr ⟨by norm_num, by norm_num, 1, 1,
    constantCode (by omega) (by decide) (by decide), by norm_num, by norm_num, ?_⟩
  rw [constant_error]
  simpa using hε.le

-- At tolerance 1/4, fewer than two pairs can be used. Thus only the origin can be
-- eventually achievable, and taking the closure cannot add a nonzero pair.
example {r : ℝ × ℝ} (hr : r ∈ macCapacityRegion constant) : r = (0, 0) := by
  have hsub : {s | ∀ᶠ n in atTop, s ∈ macBlockAchievableRates constant n (1 / 4)} ⊆
      ({(0, 0)} : Set (ℝ × ℝ)) := by
    intro s hs
    obtain ⟨N, hN⟩ := eventually_atTop.mp hs
    exact Set.mem_singleton_iff.mpr (quarter_only_zero (hN N le_rfl))
  have h := closure_mono hsub (mem_macCapacityRegion_iff.mp hr (1 / 4) (by norm_num))
  simpa only [closure_singleton, Set.mem_singleton_iff] using h


-- Client use of convexity: equal and unequal rational weights between two capacity pairs.
example {W : Fin 2 × Fin 2 → PMF (Fin 2 × Fin 2)} {r r' : ℝ × ℝ}
    (hr : r ∈ macCapacityRegion W) (hr' : r' ∈ macCapacityRegion W) :
    (1 / 2 : ℝ) • r + (1 / 2 : ℝ) • r' ∈ macCapacityRegion W :=
  convex_macCapacityRegion W hr hr' (by norm_num) (by norm_num) (by norm_num)

example {W : Fin 2 × Fin 2 → PMF (Fin 2 × Fin 2)} {r r' : ℝ × ℝ}
    (hr : r ∈ macCapacityRegion W) (hr' : r' ∈ macCapacityRegion W) :
    (1 / 3 : ℝ) • r + (2 / 3 : ℝ) • r' ∈ macCapacityRegion W :=
  convex_macCapacityRegion W hr hr' (by norm_num) (by norm_num) (by norm_num)

-- Endpoint weights return the original pair.
example {r r' : ℝ × ℝ} (hr : r ∈ macCapacityRegion constant)
    (hr' : r' ∈ macCapacityRegion constant) :
    (0 : ℝ) • r + (1 : ℝ) • r' ∈ macCapacityRegion constant :=
  convex_macCapacityRegion constant hr hr' le_rfl zero_le_one (by norm_num)

-- An empty input alphabet admits no code, and the empty region is convex.
example : Convex ℝ (macCapacityRegion fun p : Empty × Unit => (p.1.elim : PMF Unit)) :=
  convex_macCapacityRegion _

end InformationTheory
