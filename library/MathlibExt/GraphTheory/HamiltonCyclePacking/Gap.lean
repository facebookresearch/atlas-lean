/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.BinomialLaw

import MathlibExt.GraphTheory.HamiltonCyclePacking.BinomialTail
import Mathlib.Tactic

/-!
# Small degrees in a random graph
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- For two distinct vertices under the given rate and threshold bounds, the probability that the
first degree is at most `t` and the second lies between it and its value plus `g` exclusively at
the upper end satisfies the stated binomial bound. -/
theorem pr_close_pair_le {n g t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (htg : (t : ℝ) + g ≤ ((n - 1 : ℕ) + 1) * p) {u v : Fin (n + 1)} (huv : u ≠ v) :
    pr (completeBoard (n + 1)) p (fun S => #{x | s(u, x) ∈ S} ≤ t ∧
      #{x | s(u, x) ∈ S} ≤ #{x | s(v, x) ∈ S} ∧ #{x | s(v, x) ∈ S} < #{x | s(u, x) ∈ S} + g) ≤
      binC (n - 1) p t * (g * binW (n - 1) p (t + g)) := by
  classical
  set m := n - 1 with hm
  have hw := fun i => binW_nonneg hp0 hp1.le (m := m) i
  -- the weights increase up to `t + g`
  have hmono : ∀ i j, i ≤ j → j ≤ t + g → binW m p i ≤ binW m p j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hij ih =>
      intro hj
      refine (ih (by omega)).trans (binW_le_succ hp0 hp1 ?_)
      have : (j : ℝ) + 1 ≤ t + g := by exact_mod_cast hj
      linarith
  have hinner : ∀ i, i ≤ t → ∑ j ∈ range (m + 1), binW m p j *
      (if i ≤ t ∧ i ≤ j ∧ j < i + g then 1 else 0) ≤ g * binW m p (t + g) := by
    intro i hi
    have h1 : ∑ j ∈ range (m + 1), binW m p j * (if i ≤ t ∧ i ≤ j ∧ j < i + g then 1 else 0) ≤
        ∑ j ∈ range (m + 1), if j ∈ Ico i (i + g) then binW m p (t + g) else 0 := by
      refine sum_le_sum fun j _ => ?_
      by_cases h2 : i ≤ j ∧ j < i + g
      · rw [ite_eq_left ⟨hi, h2⟩, ite_eq_left (mem_Ico.mpr h2), mul_one]
        exact hmono j (t + g) (by omega) le_rfl
      · rw [ite_eq_right fun h => h2 h.2, ite_eq_right fun h => h2 (mem_Ico.mp h), mul_zero]
    refine h1.trans ?_
    rw [← sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg (t := Ico i (i + g))
      (fun j hj => (mem_filter.mp hj).2) fun _ _ _ => hw _).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel_left]
  have hsum : ∀ Q : ℕ → ℕ → Prop, (∀ i j, Q i j → i ≤ t ∧ i ≤ j ∧ j < i + g) →
      ∑ i ∈ range (m + 1), binW m p i * ∑ j ∈ range (m + 1),
        binW m p j * (if Q i j then 1 else 0) ≤ binC m p t * (g * binW m p (t + g)) := by
    intro Q hQ
    unfold binC
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ≤ t
    · rw [ite_eq_left hi]
      refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun j _ => ?_) (hinner i hi)) (hw i)
      refine mul_le_mul_of_nonneg_left ?_ (hw j)
      by_cases h : Q i j
      · rw [ite_eq_left h, ite_eq_left (hQ i j h)]
      · rw [ite_eq_right h]; split_ifs <;> norm_num
    · rw [ite_eq_right hi, zero_mul, sum_eq_zero fun j _ => ?_, mul_zero]
      rw [ite_eq_right fun h => hi (hQ i j h).1, mul_zero]
  rw [pr_two_degrees huv p fun i j => i ≤ t ∧ i ≤ j ∧ j < i + g]
  have h1 := hsum (fun i j => i + 1 ≤ t ∧ i + 1 ≤ j + 1 ∧ j + 1 < i + 1 + g)
    fun i j h => ⟨by omega, by omega, by omega⟩
  have h2 := hsum (fun i j => i ≤ t ∧ i ≤ j ∧ j < i + g) fun i j h => h
  have h3 : 0 ≤ 1 - p := by linarith
  calc _ ≤ p * (binC m p t * (g * binW m p (t + g))) +
        (1 - p) * (binC m p t * (g * binW m p (t + g))) := by gcongr
    _ = _ := by ring

/- Two degrees are both small almost independently. -/
private theorem pr_two_small_le {n t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {u v : Fin (n + 1)}
    (huv : u ≠ v) : pr (completeBoard (n + 1)) p (fun S => #{x | s(u, x) ∈ S} ≤ t ∧
      #{x | s(v, x) ∈ S} ≤ t) ≤ binC (n - 1) p t ^ 2 := by
  classical
  set m := n - 1 with hm
  have hw := fun i => binW_nonneg hp0 hp1 (m := m) i
  have hsum : ∀ Q : ℕ → ℕ → Prop, (∀ i j, Q i j → i ≤ t ∧ j ≤ t) →
      ∑ i ∈ range (m + 1), binW m p i * ∑ j ∈ range (m + 1),
        binW m p j * (if Q i j then 1 else 0) ≤ binC m p t ^ 2 := by
    intro Q hQ
    unfold binC
    rw [sq, sum_mul]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ≤ t
    · rw [ite_eq_left hi]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (hw i)
      by_cases h : Q i j
      · rw [ite_eq_left h, ite_eq_left (hQ i j h).2, mul_one]
      · rw [ite_eq_right h, mul_zero]; split_ifs <;> [exact hw j; exact le_rfl]
    · rw [ite_eq_right hi, zero_mul, sum_eq_zero fun j _ => ?_, mul_zero]
      rw [ite_eq_right fun h => hi (hQ i j h).1, mul_zero]
  rw [pr_two_degrees huv p fun i j => i ≤ t ∧ j ≤ t]
  have h1 := hsum (fun i j => i + 1 ≤ t ∧ j + 1 ≤ t) fun i j h => ⟨by omega, by omega⟩
  have h2 := hsum (fun i j => i ≤ t ∧ j ≤ t) fun i j h => h
  have h3 : 0 ≤ 1 - p := by linarith
  calc _ ≤ p * binC m p t ^ 2 + (1 - p) * binC m p t ^ 2 := by gcongr
    _ = _ := by ring

/- The probability of a small degree. -/
private theorem pr_small_bounds {n t : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : Fin (n + 1)) : (1 - p) * binC (n - 1) p t ≤
        pr (completeBoard (n + 1)) p (fun S => #{x | s(u, x) ∈ S} ≤ t) ∧
      pr (completeBoard (n + 1)) p (fun S => #{x | s(u, x) ∈ S} ≤ t) ≤ binC (n - 1) p t := by
  classical
  obtain ⟨v, huv⟩ : ∃ v : Fin (n + 1), u ≠ v := by
    have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨v, hv⟩ := exists_ne u
    exact ⟨v, hv.symm⟩
  set m := n - 1 with hm
  have hw := fun i => binW_nonneg hp0 hp1 (m := m) i
  have h3 : 0 ≤ 1 - p := by linarith
  rw [pr_two_degrees huv p fun i _ => i ≤ t]
  have h1 : ∀ (P : ℕ → Prop), ∑ i ∈ range (m + 1), binW m p i * ∑ j ∈ range (m + 1),
      binW m p j * (if P i then 1 else 0) = ∑ i ∈ range (m + 1), if P i then binW m p i else 0 := by
    intro P
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, sum_binW, one_mul]
    split_ifs <;> simp
  rw [h1 fun i => i + 1 ≤ t, h1 fun i => i ≤ t]
  constructor
  · have h7 : (1 - p) * binC m p t = 0 + (1 - p) * binC m p t := (zero_add _).symm
    rw [h7]
    refine add_le_add (mul_nonneg hp0 (sum_nonneg fun i _ => ?_)) (le_of_eq ?_)
    · split_ifs <;> [exact hw i; exact le_rfl]
    · unfold binC; congr!
  · have h7 : p * binC m p t + (1 - p) * binC m p t = binC m p t := by ring
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hp0) (le_of_eq ?_)) h7.le
    · unfold binC
      refine sum_le_sum fun i _ => ?_
      by_cases h : i + 1 ≤ t
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h]; split_ifs <;> [exact hw i; exact le_rfl]
    · unfold binC; congr!

/-- Product-weight expectation commutes with finite sums. -/
theorem ex_sum {α ι : Type*} (E : Finset α) (ρ : ℝ) (V : Finset ι) (f : ι → Finset α → ℝ) :
    ex E ρ (fun S => ∑ i ∈ V, f i S) = ∑ i ∈ V, ex E ρ (f i) := by
  unfold ex
  rw [sum_comm]
  exact sum_congr rfl fun S _ => mul_sum _ _ _

/-- On `n + 1` vertices with `n ≥ 1`, `0 ≤ p ≤ 1 / 2` and `0 < ω ≤ (n + 1) binC (n - 1) p t`, the
probability that all degrees exceed `t` is at most `4 / ω + 8p`. -/
theorem pr_no_small_le {n t : ℕ} {p ω : ℝ} (hn : 1 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hω : 0 < ω) (hA : ω ≤ (n + 1) * binC (n - 1) p t) :
    pr (completeBoard (n + 1)) p (fun S => ∀ v, t < #{x | s(v, x) ∈ S}) ≤ 4 / ω + 8 * p := by
  classical
  set B := binC (n - 1) p t with hB
  set E := completeBoard (n + 1)
  have hp1' : p ≤ 1 := by linarith
  let P : Fin (n + 1) → Finset (Sym2 (Fin (n + 1))) → Prop := fun v S => #{x | s(v, x) ∈ S} ≤ t
  let Z : Finset (Sym2 (Fin (n + 1))) → ℝ := fun S => ∑ v, if P v S then 1 else 0
  set μ := ∑ v, pr E p (P v) with hμ
  have hZ : ex E p Z = μ := by
    simp only [Z]
    rw [ex_sum]
    exact sum_congr rfl fun v _ => by rw [pr_eq_ex]; congr!
  have hZ2 : ex E p (fun S => Z S ^ 2) = ∑ u, ∑ v, pr E p fun S => P u S ∧ P v S := by
    have h1 : ∀ S, Z S ^ 2 = ∑ u, ∑ v, if P u S ∧ P v S then (1 : ℝ) else 0 := by
      intro S
      simp only [Z, sq, sum_mul_sum]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      by_cases h1 : P u S <;> by_cases h2 : P v S <;> simp [h1, h2]
    simp only [h1]
    rw [ex_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [ex_sum]
    exact sum_congr rfl fun v _ => by rw [pr_eq_ex]; congr!
  have hB0 : 0 ≤ B := binC_mono_nonneg hp0 hp1' t
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hμ1 : (n + 1) * ((1 - p) * B) ≤ μ := by
    have h1 : ∑ _v : Fin (n + 1), (1 - p) * B ≤ μ :=
      sum_le_sum fun v _ => (pr_small_bounds hn hp0 hp1' v).1
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    exact h1
  have hμ2 : μ ≤ (n + 1) * B := by
    have h1 : μ ≤ ∑ _v : Fin (n + 1), B :=
      sum_le_sum fun v _ => (pr_small_bounds hn hp0 hp1' v).2
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    exact h1
  have hpairs : ∑ u, ∑ v, pr E p (fun S => P u S ∧ P v S) ≤ (n + 1) * B + ((n + 1) * B) ^ 2 := by
    have h1 : ∀ u : Fin (n + 1), ∑ v, pr E p (fun S => P u S ∧ P v S) ≤ B + (n + 1) * B ^ 2 := by
      intro u
      rw [← add_sum_erase _ _ (mem_univ u)]
      refine add_le_add ?_ ?_
      · refine le_trans (le_of_eq (pr_congr fun S _ => ?_)) (pr_small_bounds hn hp0 hp1' u).2
        exact and_self_iff
      · refine (sum_le_sum fun v hv => pr_two_small_le hp0 hp1' (ne_of_mem_erase hv).symm).trans ?_
        rw [sum_const, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.add_sub_cancel]
        gcongr
        linarith
    refine (sum_le_sum fun u _ => h1 u).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  -- the second moment inequality
  have hkey : μ ^ 2 * pr E p (fun S => ∀ v, t < #{x | s(v, x) ∈ S}) ≤
      (n + 1) * B + ((n + 1) * B) ^ 2 - μ ^ 2 := by
    have h1 : ex E p (fun S => μ ^ 2 * if ∀ v, t < #{x | s(v, x) ∈ S} then 1 else 0) ≤
        ex E p fun S => (Z S ^ 2 + (-(2 * μ)) * Z S) + μ ^ 2 := by
      refine ex_mono hp0 hp1' fun S _ => ?_
      by_cases h2 : ∀ v, t < #{x | s(v, x) ∈ S}
      · have h3 : Z S = 0 := sum_eq_zero fun v _ => ite_eq_right (not_le.mpr (h2 v))
        rw [ite_eq_left h2, h3]
        linarith
      · rw [ite_eq_right h2, mul_zero]
        nlinarith [sq_nonneg (Z S - μ)]
    rw [ex_const_mul, ex_add, ex_add, ex_const_mul, ex_const, hZ, hZ2] at h1
    have h4 : pr E p (fun S => ∀ v, t < #{x | s(v, x) ∈ S}) =
        ex E p fun S => if ∀ v, t < #{x | s(v, x) ∈ S} then 1 else 0 := by
      rw [pr_eq_ex]
      congr!
    rw [h4]
    nlinarith
  set A := (n + 1) * B with hAdef
  have hA0 : 0 < A := hω.trans_le hA
  have hq : 1 / 2 ≤ 1 - p := by linarith
  have hμ1' : (1 - p) * A ≤ μ := by linarith
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ1'
  have hPr0 : 0 ≤ pr E p (fun S => ∀ v, t < #{x | s(v, x) ∈ S}) := pr_nonneg hp0 hp1'
  have h1 : ((1 - p) * A) ^ 2 ≤ μ ^ 2 := by gcongr
  have h2 : ((1 - p) * A) ^ 2 * pr E p (fun S => ∀ v, t < #{x | s(v, x) ∈ S}) ≤
      A + A ^ 2 - ((1 - p) * A) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1 hPr0
    linarith
  have h3 : 1 / 4 * A ^ 2 ≤ ((1 - p) * A) ^ 2 := by
    have h7 : ((1 - p) * A) ^ 2 = (1 - p) ^ 2 * A ^ 2 := by ring
    have h8 : 1 / 4 ≤ (1 - p) ^ 2 := by nlinarith
    rw [h7]
    exact mul_le_mul_of_nonneg_right h8 (sq_nonneg A)
  have h4 : A ^ 2 - ((1 - p) * A) ^ 2 ≤ 2 * p * A ^ 2 := by
    have h7 : 2 * p * A ^ 2 - (A ^ 2 - ((1 - p) * A) ^ 2) = (p * A) ^ 2 := by ring
    linarith [sq_nonneg (p * A)]
  have h5 : 1 / 4 * A ^ 2 * pr E p (fun S => ∀ v, t < #{x | s(v, x) ∈ S}) ≤
      A + 2 * p * A ^ 2 := by
    have := mul_le_mul_of_nonneg_right h3 hPr0
    linarith
  have h6 : A ≤ A ^ 2 / ω := by
    rw [le_div_iff₀ hω, sq]; gcongr
  have h7 : 1 / 4 * A ^ 2 * pr E p (fun S => ∀ v, t < #{x | s(v, x) ∈ S}) ≤
      1 / 4 * A ^ 2 * (4 / ω + 8 * p) := by
    calc _ ≤ _ := h5
      _ ≤ A ^ 2 / ω + 2 * p * A ^ 2 := by linarith
      _ = _ := by ring
  exact le_of_mul_le_mul_left h7 (by positivity)

end MathlibExt.GraphTheory.HamiltonCyclePacking
