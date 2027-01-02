/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.CantorReturns
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the laws of discounted returns

The rewards are fair coin flips with values 0 and 1: the coordinates of an infinite product of
fair coins.

* With discount 1/2 the return is uniform on [0, 2]; its law gives mass exactly 1/2 to the
  numbers at most 1.
* With discount 1/3 the law of the return is singular to Lebesgue measure, has no density and
  has no atom.
* With discount 0 the return is the first coin flip, which is 0 with probability 1/2: without
  a positive discount the return can have an atom (negative control).

Every hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.CantorReturns

open Cslib.Algorithms.Lean.CantorReturns MathlibExt.DiscountedSum MeasureTheory
  ProbabilityTheory
open scoped ENNReal

/-- A fair coin with faces 0 and 1. -/
private noncomputable def coin : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count

private instance isProbabilityMeasure_coin : IsProbabilityMeasure coin :=
  ⟨by
    rw [coin, smul_apply, Measure.count_univ, smul_eq_mul]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

-- each face has probability one half
private lemma coin_singleton (j : Fin 2) : coin {j} = (2 : ℝ≥0∞)⁻¹ := by
  rw [coin, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

/-- Independent fair coin flips, one for each time. -/
private noncomputable def coins : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ => coin

private instance isProbabilityMeasure_coins : IsProbabilityMeasure coins := by
  unfold coins
  infer_instance

-- the flips are independent
private lemma iIndepFun_coins : iIndepFun (fun t (ω : ℕ → Fin 2) => ω t) coins :=
  iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id

-- each flip shows each face with probability one half
private lemma coins_flip (t : ℕ) (j : Fin 2) :
    coins ((fun ω : ℕ → Fin 2 => ω t) ⁻¹' {j}) = (2 : ℝ≥0∞)⁻¹ := by
  rw [← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton j), coins,
    Measure.infinitePi_map_eval, coin_singleton]

-- the reward of a flip is 0 or 1
private lemma flip_mem (j : Fin 2) : ((j : ℕ) : ℝ) ∈ ({0, 1} : Finset ℝ) := by
  fin_cases j <;> simp

/-- With discount one half the return of fair coin flips is uniform on the interval from 0
to 2. -/
theorem coins_half_uniform :
    coins.map (fun ω => discountedValue (1 / 2) fun t => ((ω t : ℕ) : ℝ))
      = (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc 0 2) := by
  have h := map_discountedValue_eq_uniform coins (le_refl 2) (fun t ω => ω t)
    (fun t => measurable_pi_apply t) iIndepFun_coins (fun t j => coins_flip t j)
  simpa using h

/-- With discount one half the law of the return of fair coin flips gives mass one half to
the numbers at most 1. -/
theorem coins_half_le_one :
    coins.map (fun ω => discountedValue (1 / 2) fun t => ((ω t : ℕ) : ℝ)) (Set.Iic 1)
      = (2 : ℝ≥0∞)⁻¹ := by
  rw [coins_half_uniform, smul_apply, Measure.restrict_apply measurableSet_Iic]
  have hI : Set.Iic (1 : ℝ) ∩ Set.Icc 0 2 = Set.Icc 0 1 := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, by linarith⟩
  rw [hI, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, smul_eq_mul, mul_one]

/-- With discount one third the law of the return of fair coin flips is singular to Lebesgue
measure and has no density. -/
theorem coins_third_singular :
    coins.map (fun ω => discountedValue (1 / 3) fun t => ((ω t : ℕ) : ℝ)) ⟂ₘ volume ∧
      ∀ f : ℝ → ℝ≥0∞,
        coins.map (fun ω => discountedValue (1 / 3) fun t => ((ω t : ℕ) : ℝ))
          ≠ volume.withDensity f := by
  have hcard : (1 / 3 : ℝ) * ({0, 1} : Finset ℝ).card < 1 := by
    rw [Finset.card_pair (by norm_num)]
    norm_num
  obtain ⟨h1, h2⟩ := map_discountedValue_singular coins (fun t ω => ((ω t : ℕ) : ℝ))
    {0, 1} (fun t ω => flip_mem (ω t)) (by norm_num) hcard
  exact ⟨h1, h2 (fun t => (measurable_of_finite (fun j : Fin 2 => ((j : ℕ) : ℝ))).comp
    (measurable_pi_apply t)) inferInstance⟩

-- a reward value is taken at one face at most
private lemma flip_preimage_subset (t : ℕ) (a : ℝ) : ∃ j : Fin 2,
    (fun ω : ℕ → Fin 2 => ((ω t : ℕ) : ℝ)) ⁻¹' {a} ⊆ (fun ω : ℕ → Fin 2 => ω t) ⁻¹' {j} := by
  by_cases ha : a = 1
  · refine ⟨1, fun ω hω => ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢
    subst ha
    generalize ω t = j at hω ⊢
    fin_cases j <;> simp_all
  · refine ⟨0, fun ω hω => ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢
    subst hω
    revert ha
    generalize ω t = j
    fin_cases j <;> simp

/-- With discount one third the return of fair coin flips has no atom. -/
theorem coins_third_no_atom (x : ℝ) :
    coins {ω | discountedValue (1 / 3) (fun t => ((ω t : ℕ) : ℝ)) = x} = 0 := by
  refine measure_discountedValue_eq_zero coins (fun t ω => ((ω t : ℕ) : ℝ))
    (iIndepFun_coins.comp (fun _ j => ((j : ℕ) : ℝ)) fun _ => measurable_of_finite _)
    {0, 1} (fun t ω => flip_mem (ω t)) (δ := 1) (D := 1) (p := 1 / 2) (by norm_num)
    (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ x
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | norm_num
  · intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  · intro t a
    obtain ⟨j, hj⟩ := flip_preimage_subset t a
    calc coins ((fun ω : ℕ → Fin 2 => ((ω t : ℕ) : ℝ)) ⁻¹' {a})
        ≤ coins ((fun ω : ℕ → Fin 2 => ω t) ⁻¹' {j}) := measure_mono hj
      _ = ENNReal.ofReal (1 / 2) := by
          rw [coins_flip, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
            ENNReal.ofReal_ofNat, one_div]

/-- With discount 0 the return of fair coin flips is 0 with probability one half: it has an
atom. -/
theorem coins_zero_atom :
    coins {ω | discountedValue 0 (fun t => ((ω t : ℕ) : ℝ)) = 0} = (2 : ℝ≥0∞)⁻¹ := by
  have hfirst : ∀ ω : ℕ → Fin 2,
      discountedValue 0 (fun t => ((ω t : ℕ) : ℝ)) = ((ω 0 : ℕ) : ℝ) := by
    intro ω
    unfold discountedValue
    rw [tsum_eq_single 0 fun t ht => by simp [zero_pow ht]]
    simp
  have hset : {ω : ℕ → Fin 2 | discountedValue 0 (fun t => ((ω t : ℕ) : ℝ)) = 0}
      = (fun ω : ℕ → Fin 2 => ω 0) ⁻¹' {0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hfirst, Set.mem_preimage, Set.mem_singleton_iff]
    generalize ω 0 = j
    fin_cases j <;> simp
  rw [hset, coins_flip]

end CSLibExtTest.Algorithms.Lean.MDP.CantorReturns
