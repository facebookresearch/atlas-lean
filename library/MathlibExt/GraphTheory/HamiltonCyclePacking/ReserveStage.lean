/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.DirectedHam
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Jumbled
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import MathlibExt.GraphTheory.HamiltonCyclePacking.Designate
import MathlibExt.GraphTheory.HamiltonCyclePacking.EvenOrient
import MathlibExt.GraphTheory.HamiltonCyclePacking.Merge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# An even regular graph and a reserve give Hamilton cycles
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

open Classical in
/-- A reserve of average degree about `d`: `Ea` serves for rotations and `Ec` for closing. -/
structure IsReserve (n : ℕ) (Ea Ec : Finset (Sym2 (Fin n))) (d : ℝ) : Prop where
  disj : Disjoint Ea Ec
  upper : UpperPairs (fun x y => s(x, y) ∈ Ea) (4 * d / n) (48 * Real.log n)
  low : ∀ C : Finset (Fin n), n / Real.log n ^ 5 ≤ #C →
    (#{v | (#{p ∈ C | s(v, p) ∈ Ea} : ℝ) < d / (16 * n) * #C} : ℝ) ≤ n / Real.log n ^ 8
  close : ∀ X Y : Finset (Fin n), n / Real.log n ^ 6 ≤ #X → n / Real.log n ^ 6 ≤ #Y →
    d / (1000 * n) * #X * #Y ≤ (pairCount (fun x y => s(x, y) ∈ Ec) X Y : ℝ)

private theorem mul_pow_step {l A : ℝ} (hl : 10 ^ 6 ≤ l) (hA : 0 ≤ A) (i : ℕ) :
    10 ^ 6 * (A * l ^ i) ≤ A * l ^ (i + 1) := by
  have h1 : 0 ≤ A * l ^ i := by positivity
  calc 10 ^ 6 * (A * l ^ i) ≤ l * (A * l ^ i) := by gcongr
    _ = _ := by ring

/- Products of the parameters of a stage. -/
private theorem stage_products {l A N k c κ κ' : ℝ} (hl0 : 0 < l) (hA0 : 0 < A) (hN0 : 0 < N)
    (hk : k ≤ 7 * l) (hκ : κ ≤ 3 * N) (hκ0 : 0 ≤ κ) (hc : c ≤ 2 * (N * l ^ 3))
    (hκ' : κ' ≤ 2 * (N * l ^ 2)) :
    k * κ ≤ 21 * l * N ∧ 4 * A / N * (k * κ) ≤ 84 * (A * l) ∧ 4 * A / N * c ≤ 8 * (A * l ^ 3) ∧
      4 * A / N * κ' ≤ 8 * (A * l ^ 2) := by
  have hkκ : k * κ ≤ 21 * l * N := by
    calc k * κ ≤ 7 * l * (3 * N) := by gcongr
      _ = _ := by ring
  refine ⟨hkκ, ?_, ?_, ?_⟩
  · calc 4 * A / N * (k * κ) ≤ 4 * A / N * (21 * l * N) := by gcongr
      _ = _ := by field_simp; norm_num
  · calc 4 * A / N * c ≤ 4 * A / N * (2 * (N * l ^ 3)) := by gcongr
      _ = _ := by field_simp; norm_num
  · calc 4 * A / N * κ' ≤ 4 * A / N * (2 * (N * l ^ 2)) := by gcongr
      _ = _ := by field_simp; norm_num

/- The numerical estimates of a stage. -/
private theorem stage_numerics {n h₀ : ℕ} {l A N : ℝ} (hl : 10 ^ 6 ≤ l) (hA : l ^ 22 ≤ A)
    (hN : 1 ≤ N) (hn : (n : ℝ) = N * l ^ 8) (hh : (h₀ : ℝ) ≤ N) (hln : l ≤ N) :
    ∃ m m' k c dr κ₁ κ' : ℕ, ∃ j : ℕ,
      (dr : ℝ) ≤ A * l ^ 8 / 40 ∧ A * l ^ 8 / 50 ≤ dr ∧
      N * l ^ 3 ≤ c ∧ N ≤ κ₁ ∧ N * l ^ 2 ≤ κ' ∧ 3 * l ≤ j ∧
      2 * (m' : ℝ) + 2 * (1 / l ^ 3 * (50 * (A * l ^ 5))) ≤ A / (16 * N) * c ∧
      2 * ((m : ℝ) + 2) ≤ 1 / l ^ 3 * dr ∧
      (∀ z : ℝ, z ≤ 1 → 2 * ((k : ℝ) * (c + 2) + c) ≤ 1 / l ^ 3 * (n - 3 * z)) ∧
      2 * j + 2 ≤ k ∧ (k : ℝ) * (κ₁ + h₀) ≤ 21 * l * N ∧ 0 < κ₁ ∧ 0 < m' ∧
      10 * (4 * A / N) * ((k : ℝ) * (κ₁ + h₀)) + 6 * (48 * l) < m ∧
      4 * A / N * c + 2 * (48 * l) < m ∧
      6 * (4 * A / N) * ((k : ℝ) * (κ₁ + h₀)) + 7 * (48 * l) < m' ∧
      5 * (4 * A / N) * κ' + 6 * (48 * l) < m' := by
  have hl0 : 0 < l := by linarith
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hN0 : 0 < N := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hlA : l ≤ A := (le_self_pow₀ hl1 (by norm_num)).trans hA
  have hA1 : 1 ≤ A := by linarith
  obtain ⟨j, j1, j2⟩ : ∃ j : ℕ, 3 * l ≤ j ∧ (j : ℝ) ≤ 3 * l + 1 :=
    ⟨⌈3 * l⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  obtain ⟨c, c1, c2⟩ : ∃ c : ℕ, N * l ^ 3 ≤ c ∧ (c : ℝ) ≤ N * l ^ 3 + 1 :=
    ⟨⌈N * l ^ 3⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  obtain ⟨κ₁, k1, k2⟩ : ∃ κ₁ : ℕ, N ≤ κ₁ ∧ (κ₁ : ℝ) ≤ N + 1 :=
    ⟨⌈N⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  obtain ⟨κ', k3, k4⟩ : ∃ κ' : ℕ, N * l ^ 2 ≤ κ' ∧ (κ' : ℝ) ≤ N * l ^ 2 + 1 :=
    ⟨⌈N * l ^ 2⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  obtain ⟨m', m1, m2⟩ : ∃ m' : ℕ, A * l ^ 3 / 100 ≤ m' ∧ (m' : ℝ) ≤ A * l ^ 3 / 100 + 1 :=
    ⟨⌈A * l ^ 3 / 100⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  obtain ⟨m, m3, m4⟩ : ∃ m : ℕ, (m : ℝ) ≤ A * l ^ 5 / 200 ∧ A * l ^ 5 / 200 - 1 ≤ m :=
    ⟨⌊A * l ^ 5 / 200⌋₊, Nat.floor_le (by positivity),
      by linarith [Nat.lt_floor_add_one (A * l ^ 5 / 200)]⟩
  obtain ⟨dr, d1, d2⟩ : ∃ dr : ℕ, (dr : ℝ) ≤ A * l ^ 8 / 40 ∧ A * l ^ 8 / 40 - 1 ≤ dr :=
    ⟨⌊A * l ^ 8 / 40⌋₊, Nat.floor_le (by positivity),
      by linarith [Nat.lt_floor_add_one (A * l ^ 8 / 40)]⟩
  -- comparison of powers
  have a0 := mul_pow_step hl hA0.le 0
  have a1 := mul_pow_step hl hA0.le 1
  have a2 := mul_pow_step hl hA0.le 2
  have a3 := mul_pow_step hl hA0.le 3
  have a4 := mul_pow_step hl hA0.le 4
  have a5 : A * l ^ 5 ≤ A * l ^ 8 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by norm_num)) hA0.le
  have n0 := mul_pow_step hl hN0.le 0
  have n1 := mul_pow_step hl hN0.le 1
  have n2 := mul_pow_step hl hN0.le 2
  have n3 := mul_pow_step hl hN0.le 3
  have n4 := mul_pow_step hl hN0.le 4
  have n5 : N * l ^ 5 ≤ N * l ^ 8 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by norm_num)) hN0.le
  simp only [zero_add, pow_zero, mul_one, Nat.reduceAdd, pow_one] at a0 a1 a2 a3 a4 n0 n1 n2 n3 n4
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  obtain ⟨k, hjk, hk⟩ : ∃ k : ℕ, 2 * j + 2 ≤ k ∧ (k : ℝ) ≤ 7 * l :=
    ⟨2 * j + 2, le_rfl, by push_cast; linarith⟩
  obtain ⟨hkκ, hANk, hANc, hANκ⟩ := stage_products (k := (k : ℝ)) (c := (c : ℝ))
    (κ := (κ₁ : ℝ) + h₀) (κ' := (κ' : ℝ)) hl0 hA0 hN0 hk (by linarith) (by positivity)
    (by linarith) (by linarith)
  refine ⟨m, m', k, c, dr, κ₁, κ', j, d1, by linarith, c1, k1, k3, j1, ?_, ?_, ?_, hjk,
    hkκ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 1 / l ^ 3 * (50 * (A * l ^ 5)) = 50 * (A * l ^ 2) := by field_simp
    have h2 : A * l ^ 3 / 16 ≤ A / (16 * N) * c := by
      calc A * l ^ 3 / 16 = A / (16 * N) * (N * l ^ 3) := by field_simp
        _ ≤ _ := by gcongr
    rw [h1]; linarith
  · have h1 : A * l ^ 5 / 50 ≤ 1 / l ^ 3 * dr := by
      calc A * l ^ 5 / 50 = 1 / l ^ 3 * (A * l ^ 8 / 50) := by field_simp
        _ ≤ _ := by gcongr; linarith
    linarith
  · intro z hz
    have h1 : N * l ^ 5 / 2 ≤ 1 / l ^ 3 * (n - 3 * z) := by
      have h2 : N * l ^ 8 / 2 ≤ n - 3 * z := by
        have : N * l ^ 5 ≤ N * l ^ 8 := by gcongr
        rw [hn]; linarith
      calc N * l ^ 5 / 2 = 1 / l ^ 3 * (N * l ^ 8 / 2) := by field_simp
        _ ≤ _ := by gcongr
    have h2 : (k : ℝ) * (c + 2) ≤ 14 * (N * l ^ 4) := by
      calc (k : ℝ) * (c + 2) ≤ 7 * l * (2 * (N * l ^ 3)) := by gcongr; linarith
        _ = _ := by ring
    linarith
  · exact_mod_cast hN0.trans_le k1
  · have h1 : (0 : ℝ) < m' := lt_of_lt_of_le (by positivity) m1
    exact_mod_cast h1
  · have h1 : 10 * (4 * A / N) * ((k : ℝ) * (κ₁ + h₀)) =
        10 * (4 * A / N * ((k : ℝ) * (κ₁ + h₀))) := by ring
    rw [h1]; linarith
  · linarith
  · have h1 : 6 * (4 * A / N) * ((k : ℝ) * (κ₁ + h₀)) =
        6 * (4 * A / N * ((k : ℝ) * (κ₁ + h₀))) := by ring
    rw [h1]; linarith
  · have h1 : 5 * (4 * A / N) * κ' = 5 * (4 * A / N * κ') := by ring
    rw [h1]; linarith

/- The permutations of an even regular graph with one arc in every cycle. -/
private theorem exists_stage_permutations {n a : ℕ} (hn : 0 < n) {W : Finset (Sym2 (Fin n))}
    (hW : ∀ e ∈ W, ¬ e.IsDiag) (hWd : ∀ v, #{u | s(v, u) ∈ W} = 2 * a) {Z : Finset (Fin n)}
    (hZ : #Z ≤ 1) {Λ : ℝ}
    (hΛ : (Z = ∅ ∧ 73 / 100 * (a : ℝ) + 10 * Real.log n ≤ Λ) ∨ (a : ℝ) ≤ Λ) :
    ∃ (σ : ℕ → Equiv.Perm (Fin n)) (Ds : ℕ → Finset (Fin n)), (∀ i < a, ∀ x, σ i x ≠ x) ∧
      (∀ i < a, ∀ x, σ i (σ i x) ≠ x) ∧
      (∀ i < a, ∀ j < a, ∀ x y, s(x, σ i x) = s(y, σ j y) → i = j) ∧
      (∀ i < a, ∀ x, s(x, σ i x) ∈ W) ∧
      (∀ i < a, ∀ v, ∃ x ∈ Ds i, (σ i).SameCycle v x) ∧
      (∀ i < a, ∀ x ∈ Ds i, x ∉ Z ∧ σ i x ∉ Z) ∧
      (∀ v, ((∑ i ∈ range a, ((if v ∈ Ds i then 1 else 0) +
        if (σ i)⁻¹ v ∈ Ds i then 1 else 0) : ℕ) : ℝ) ≤ Λ) ∧
      ((∑ i ∈ range a, #(Ds i) : ℕ) : ℝ) ≤ 16 * n * √a + a := by
  classical
  obtain ⟨S, s1, s2, s3, s4⟩ := exists_even_orientation W hW hWd
  obtain ⟨σ, t1, t2, t3⟩ := exists_perm_family a S s1 s2
  have hσW : ∀ i < a, ∀ x, s(x, σ i x) ∈ W := fun i hi x => s3 x _ (t1 i hi x)
  have hσ : ∀ i < a, ∀ x, σ i x ≠ x := fun i hi x h => hW _ (hσW i hi x) (by simp [h])
  have hσ2 : ∀ i < a, ∀ x, σ i (σ i x) ≠ x := fun i hi x h => by
    have h1 := t1 i hi (σ i x)
    rw [h] at h1
    exact s4 _ _ h1 (t1 i hi x)
  have hσd : ∀ i < a, ∀ j < a, ∀ x y, s(x, σ i x) = s(y, σ j y) → i = j := by
    intro i hi j hj x y h
    rcases Sym2.eq_iff.mp h with ⟨rfl, h2⟩ | ⟨h1, h2⟩
    · exact t2 i hi j hj x h2
    · have h3 := t1 i hi x
      have h4 := t1 j hj y
      rw [← h1] at h4
      rw [h2] at h3
      exact absurd h4 (s4 _ _ h3)
  obtain ⟨Ds, d1, d2, d3, d4⟩ : ∃ Ds : ℕ → Finset (Fin n),
      (∀ i < a, ∀ v, ∃ x ∈ Ds i, (σ i).SameCycle v x) ∧
      (∀ i < a, OnDistinctCycles (σ i) (Ds i)) ∧ (∀ i < a, ∀ x ∈ Ds i, x ∉ Z ∧ σ i x ∉ Z) ∧
      ∀ v, ((∑ i ∈ range a, ((if v ∈ Ds i then 1 else 0) +
        if (σ i)⁻¹ v ∈ Ds i then 1 else 0) : ℕ) : ℝ) ≤ Λ := by
    rcases hΛ with ⟨rfl, hΛ⟩ | hΛ
    · obtain ⟨Ds, d1, d2, d3⟩ := exists_designated_family hn a σ hσ hσ2
      exact ⟨Ds, d1, d2, by simp, fun v => (d3 v).trans hΛ⟩
    · have hex : ∀ i, ∃ D : Finset (Fin n), i < a → (∀ v, ∃ x ∈ D, (σ i).SameCycle v x) ∧
          OnDistinctCycles (σ i) D ∧ ∀ x ∈ D, x ∉ Z ∧ σ i x ∉ Z := by
        intro i
        by_cases hi : i < a
        · obtain ⟨D, h1, h2, h3⟩ := exists_cycle_representatives (σ i)
            (fun x => x ∉ Z ∧ σ i x ∉ Z) (fun v => by
              have r1 : (σ i).SameCycle v (σ i v) := ⟨1, by simp⟩
              have r2 : (σ i).SameCycle v (σ i (σ i v)) := r1.trans ⟨1, by simp⟩
              have hZ' : ∀ x ∈ Z, ∀ y ∈ Z, x = y := card_le_one.mp hZ
              by_cases c1 : v ∈ Z
              · refine ⟨σ i v, r1, fun h => hσ i hi v (hZ' _ h _ c1), fun h => ?_⟩
                exact hσ2 i hi v (hZ' _ h _ c1)
              · by_cases c2 : σ i v ∈ Z
                · refine ⟨σ i (σ i v), r2, fun h => hσ i hi _ (hZ' _ h _ c2), fun h => ?_⟩
                  exact hσ2 i hi _ (hZ' _ h _ c2)
                · exact ⟨v, Equiv.Perm.SameCycle.refl _ _, c1, c2⟩)
          exact ⟨D, fun _ => ⟨h1, h2, h3⟩⟩
        · exact ⟨∅, fun h => absurd h hi⟩
      choose Ds hDs using hex
      refine ⟨Ds, fun i hi => (hDs i hi).1, fun i hi => (hDs i hi).2.1, fun i hi => (hDs i hi).2.2,
        fun v => le_trans ?_ hΛ⟩
      have h1 : ∑ i ∈ range a, ((if v ∈ Ds i then 1 else 0) +
          if (σ i)⁻¹ v ∈ Ds i then 1 else 0) ≤ ∑ _i ∈ range a, 1 := by
        refine sum_le_sum fun i hi => ?_
        have hi' := mem_range.mp hi
        by_cases c1 : v ∈ Ds i <;> by_cases c2 : (σ i)⁻¹ v ∈ Ds i
        · exfalso
          have h6 : σ i ((σ i)⁻¹ v) = v := (σ i).apply_symm_apply v
          have h7 : (σ i).SameCycle ((σ i)⁻¹ v) v := ⟨1, by rw [zpow_one, h6]⟩
          have h8 := (hDs i hi').2.1 _ c2 _ c1 h7
          exact hσ i hi' v (by rw [h8] at h6; exact h6)
        · simp only [c1, c2, ite_true, ite_false]; omega
        · simp only [c1, c2, ite_true, ite_false]; omega
        · simp only [c1, c2, ite_false]; omega
      rw [sum_const, card_range, smul_eq_mul, mul_one] at h1
      exact_mod_cast h1
  refine ⟨σ, Ds, hσ, hσ2, hσd, hσW, d1, d3, d4, ?_⟩
  push_cast
  calc ∑ i ∈ range a, (#(Ds i) : ℝ) ≤ ∑ i ∈ range a, (8 * n * (1 / √((i : ℝ) + 1)) + 1) := by
        refine sum_le_sum fun i hi => ?_
        have := t3 i (mem_range.mp hi) (Ds i) (d2 i (mem_range.mp hi))
        rw [mul_one_div]; exact this
    _ = 8 * n * ∑ i ∈ range a, 1 / √((i : ℝ) + 1) + a := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]
    _ ≤ 8 * n * (2 * √a) + a := by gcongr; exact sum_inv_sqrt_le a
    _ = _ := by ring

/- The growth of the sum of exponentials of the loads in a stage. -/
private theorem stage_potential {n a : ℕ} {l A : ℝ} (hn : 10 ≤ n) (hl : 10 ^ 6 ≤ l)
    (hnl : l = Real.log n) (hA : l ^ 22 ≤ A) (hAn : A * l ^ 8 ≤ n)
    (ha : (a : ℝ) ≤ 11 / 10 * (A * l ^ 8)) :
    (n : ℝ) * ((1 + 2 / (n : ℝ) ^ 2) * Real.exp (20 * (1 / l ^ 3))) ^ a ≤
      Real.exp (24 * (A * l ^ 5)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have h1 : (1 + 2 / (n : ℝ) ^ 2) * Real.exp (20 * (1 / l ^ 3)) ≤
      Real.exp (2 / (n : ℝ) ^ 2 + 20 * (1 / l ^ 3)) := by
    rw [Real.exp_add]
    have := Real.add_one_le_exp (2 / (n : ℝ) ^ 2)
    gcongr
    linarith
  have h2 : (n : ℝ) = Real.exp l := by rw [hnl, Real.exp_log hn0]
  calc (n : ℝ) * ((1 + 2 / (n : ℝ) ^ 2) * Real.exp (20 * (1 / l ^ 3))) ^ a ≤
      n * Real.exp (2 / (n : ℝ) ^ 2 + 20 * (1 / l ^ 3)) ^ a := by gcongr
    _ = Real.exp (l + a * (2 / (n : ℝ) ^ 2 + 20 * (1 / l ^ 3))) := by
        rw [← Real.exp_nat_mul, Real.exp_add]
        congr 1
    _ ≤ Real.exp (24 * (A * l ^ 5)) := by
        refine Real.exp_le_exp.mpr ?_
        have h3 : (a : ℝ) * (2 / (n : ℝ) ^ 2) ≤ 1 := by
          rw [mul_div_assoc', div_le_one (by positivity)]
          have : (a : ℝ) * 2 ≤ 11 / 10 * n * 2 := by gcongr; linarith
          nlinarith
        have h4 : (a : ℝ) * (20 * (1 / l ^ 3)) ≤ 22 * (A * l ^ 5) := by
          calc (a : ℝ) * (20 * (1 / l ^ 3)) ≤ 11 / 10 * (A * l ^ 8) * (20 * (1 / l ^ 3)) := by
                gcongr
            _ = _ := by field_simp; norm_num
        have h5 : l ≤ A := (le_self_pow₀ hl1 (by norm_num)).trans hA
        have h6 : 1 * A ≤ l ^ 5 * A := by gcongr; exact one_le_pow₀ hl1
        have h7 : 1 ≤ A := by linarith
        linarith

/- Sizes of the parameters of a stage. -/
private theorem stage_sizes {l d n : ℝ} (hl : 10 ^ 6 ≤ l) (hd : l ^ 30 ≤ d) (hn : l ^ 9 ≤ n) :
    ∃ A N : ℝ, d = A * l ^ 8 ∧ n = N * l ^ 8 ∧ l ^ 22 ≤ A ∧ l ≤ N ∧ 0 < A ∧ 0 < N ∧ 1 ≤ A ∧
      10 ^ 6 * (A * l ^ 5) ≤ A * l ^ 8 ∧ l ≤ A * l ^ 2 / 10 ^ 6 ∧
      10 ^ 6 * (A * l ^ 2) ≤ A * l ^ 5 := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hA22 : l ^ 22 ≤ d / l ^ 8 := by
    rw [le_div_iff₀ (by positivity)]
    calc l ^ 22 * l ^ 8 = l ^ 30 := by ring
      _ ≤ d := hd
  have hlN : l ≤ n / l ^ 8 := by
    rw [le_div_iff₀ (by positivity)]
    calc l * l ^ 8 = l ^ 9 := by ring
      _ ≤ n := hn
  have hA0 : 0 < d / l ^ 8 := lt_of_lt_of_le (by positivity) hA22
  have hA1 : 1 ≤ d / l ^ 8 := (one_le_pow₀ hl1).trans hA22
  have h3 : (10 : ℝ) ^ 6 ≤ l ^ 3 := hl.trans (le_self_pow₀ hl1 (by norm_num))
  refine ⟨d / l ^ 8, n / l ^ 8, by field_simp, by field_simp, hA22, hlN, hA0, by linarith, hA1,
    ?_, ?_, ?_⟩
  · calc 10 ^ 6 * (d / l ^ 8 * l ^ 5) ≤ l ^ 3 * (d / l ^ 8 * l ^ 5) := by gcongr
      _ = _ := by ring
  · rw [le_div_iff₀ (by norm_num)]
    calc l * 10 ^ 6 ≤ l * l := by gcongr
      _ = 1 * l ^ 2 := by ring
      _ ≤ d / l ^ 8 * l ^ 2 := by gcongr
  · calc 10 ^ 6 * (d / l ^ 8 * l ^ 2) ≤ l ^ 3 * (d / l ^ 8 * l ^ 2) := by gcongr
      _ = _ := by ring

/- The square root of the degree. -/
private theorem stage_sqrt {l d n a T : ℝ} (hl : 10 ^ 6 ≤ l) (hd : l ^ 30 ≤ d) (hdn : d ≤ n)
    (ha : a ≤ 11 / 10 * d) (hT : T ≤ 16 * n * √a + a) :
    √d * √d = d ∧ l ^ 15 ≤ √d ∧ T ≤ 19 * (n * √d) := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hn0 : 0 < n := by linarith
  have hsq : √d * √d = d := Real.mul_self_sqrt hd0.le
  have hsq15 : l ^ 15 ≤ √d := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (l ^ 15) ^ 2 = l ^ 30 := by ring
      _ ≤ d := hd
  have hsa : √a ≤ 11 / 10 * √d := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, sq √d, hsq]
    linarith
  have h1 : 1 ≤ √d := (one_le_pow₀ hl1).trans hsq15
  have hdsn : d ≤ n * √d := by
    calc d ≤ n * 1 := by linarith
      _ ≤ n * √d := by gcongr
  refine ⟨hsq, hsq15, hT.trans ?_⟩
  have h2 : 16 * n * √a ≤ 16 * n * (11 / 10 * √d) := by gcongr
  linarith

/- Few vertices have a large load. -/
private theorem stage_heavy {l d n A N T h : ℝ} (hl : 10 ^ 6 ≤ l) (hd' : d = A * l ^ 8)
    (hn' : n = N * l ^ 8) (hA0 : 0 < A) (hN0 : 0 < N) (hsq : √d * √d = d) (hsq15 : l ^ 15 ≤ √d)
    (hT : T ≤ 19 * (n * √d)) (hh : h * (25 * (A * l ^ 5)) ≤ 2 * T) : h ≤ N := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hn0 : 0 < n := by rw [hn']; positivity
  have hs0 : 0 < √d := lt_of_lt_of_le (by positivity) hsq15
  have h2 : 2 * T ≤ N * (25 * (A * l ^ 5)) := by
    have h3 : N * (25 * (A * l ^ 5)) = 25 * (N * l ^ 8) * (A * l ^ 8) / l ^ 11 := by
      field_simp
    rw [h3, ← hn', ← hd', le_div_iff₀ (by positivity)]
    calc 2 * T * l ^ 11 ≤ 2 * (19 * (n * √d)) * l ^ 11 := by gcongr
      _ = 38 * ((n * √d) * l ^ 11) := by ring
      _ ≤ 25 * l * ((n * √d) * l ^ 11) := by gcongr; linarith
      _ = 25 * (n * √d) * l ^ 12 := by ring
      _ ≤ 25 * (n * √d) * √d := by
          gcongr
          exact (pow_le_pow_right₀ hl1 (by norm_num)).trans hsq15
      _ = 25 * n * d := by rw [mul_assoc, mul_assoc n, hsq]; ring
  exact le_of_mul_le_mul_right (hh.trans h2) (by positivity)

/- The closing pairs outnumber the used ones. -/
private theorem stage_close {l d n N T : ℝ} (hl : 10 ^ 6 ≤ l) (hd0 : 0 < d)
    (hn' : n = N * l ^ 8) (hN0 : 0 < N) (hsq : √d * √d = d) (hsq15 : l ^ 15 ≤ √d)
    (hT : T ≤ 19 * (n * √d)) : 2 * T < d / (1000 * n) * (N * l ^ 2) * (N * l ^ 2) := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hn0 : 0 < n := by rw [hn']; positivity
  have hs0 : 0 < √d := lt_of_lt_of_le (by positivity) hsq15
  have h3 : d / (1000 * n) * (N * l ^ 2) * (N * l ^ 2) = √d * √d * n / (1000 * l ^ 12) := by
    rw [hsq, hn']; field_simp
  rw [h3, lt_div_iff₀ (by positivity)]
  have h4 : 38000 * l ^ 12 < √d := by
    refine lt_of_lt_of_le ?_ hsq15
    calc 38000 * l ^ 12 < l ^ 3 * l ^ 12 := by
          gcongr
          calc (38000 : ℝ) < l := by linarith
            _ ≤ l ^ 3 := le_self_pow₀ hl1 (by norm_num)
      _ = _ := by ring
  calc 2 * T * (1000 * l ^ 12) ≤ 2 * (19 * (n * √d)) * (1000 * l ^ 12) := by gcongr
    _ = 38000 * l ^ 12 * (n * √d) := by ring
    _ < √d * (n * √d) := by gcongr
    _ = _ := by ring

/- The number of rotations is large enough. -/
private theorem stage_rotations {n j : ℕ} {l N x : ℝ} (hl : 10 ^ 6 ≤ l) (hln : l = Real.log n)
    (hn' : (n : ℝ) = N * l ^ 8) (hN0 : 0 < N) (hj : 3 * l ≤ j) (hx : x ≤ 21 * l * N) :
    2 * x < 2 ^ j := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hn0 : (0 : ℝ) < n := by rw [hn']; positivity
  have h2 : (n : ℝ) ≤ 2 ^ j := by
    have h3 : Real.log n ≤ j * Real.log 2 := by
      rw [← hln]
      have := Real.log_two_gt_d9
      nlinarith
    rw [← Real.log_pow] at h3
    exact (Real.log_le_log_iff hn0 (by positivity)).mp h3
  have h4 : 42 * l < l ^ 8 := by
    calc 42 * l < l * l := by gcongr; linarith
      _ = l ^ 2 := by ring
      _ ≤ l ^ 8 := pow_le_pow_right₀ hl1 (by norm_num)
  calc 2 * x ≤ 2 * (21 * l * N) := by gcongr
    _ = 42 * l * N := by ring
    _ < l ^ 8 * N := by gcongr
    _ = n := by rw [hn']; ring
    _ ≤ _ := h2

/-- For sufficiently large `n`, a `2a`-regular graph with the stated disjoint reserve, degree and
size conditions admits `a` Hamilton cycles in its union with the reserve. -/
theorem exists_reserve_cycles : ∀ᶠ n : ℕ in Filter.atTop, ∀ (a : ℕ) (d Λ : ℝ)
    (W Ea Ec : Finset (Sym2 (Fin n))) (Z : Finset (Fin n)), Real.log n ^ 30 ≤ d → d ≤ n →
    (a : ℝ) ≤ 11 / 10 * d → IsReserve n Ea Ec d → (∀ e ∈ W, ¬ e.IsDiag) →
    (∀ v, #{u | s(v, u) ∈ W} = 2 * a) → Disjoint W Ea → Disjoint W Ec → #Z ≤ 1 →
    ((Z = ∅ ∧ 73 / 100 * (a : ℝ) + 10 * Real.log n ≤ Λ) ∨ (a : ℝ) ≤ Λ) →
    (∀ v ∉ Z, Λ + d / 20 ≤ #{p | s(v, p) ∈ Ea}) →
    ∃ τ : ℕ → Equiv.Perm (Fin n), (∀ i < a, IsFullCycle (τ i)) ∧
      (∀ i < a, ∀ x, s(x, τ i x) ∈ W ∪ (Ea ∪ Ec)) ∧
      ∀ i < a, ∀ j < a, ∀ x y, s(x, τ i x) = s(y, τ j y) → i = j ∧ x = y := by
  classical
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : ∀ᶠ n : ℕ in Filter.atTop, Real.log n ^ 9 ≤ n := by
    have h1 := (Real.isLittleO_pow_log_id_atTop (n := 9)).bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, Filter.eventually_ge_atTop 1]
      with n h2 hn
    have h3 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    simp only [id, one_mul, Real.norm_eq_abs] at h2
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h2
    exact h2
  filter_upwards [hlog.eventually_ge_atTop (10 ^ 6), hpow, Filter.eventually_ge_atTop 10] with n
    hl hp hn a d Λ W Ea Ec Z hd hdn ha hR hW hWd hWa hWc hZ hΛ hdeg
  have hn1 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨σ, Ds, hσ, hσ2, hσd, hσW, d1, d3, d4, d5⟩ := exists_stage_permutations (by omega) hW hWd
    hZ hΛ
  obtain ⟨l, hlq⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  rw [← hlq] at hl hp hd
  obtain ⟨A, N, hd', hn', hA22, hlN, hA0, hN0, hA1, hA5, hlA, hA2⟩ := stage_sizes hl hd hp
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hd0 : 0 < d := by rw [hd']; positivity
  set T₀ := ∑ i ∈ range a, #(Ds i) with hT₀
  obtain ⟨hsq, hsq15, hT₀'⟩ := stage_sqrt hl hd hdn ha d5
  -- the loads
  let lD : Fin n → ℕ := fun v => ∑ i ∈ range a, ((if v ∈ Ds i then 1 else 0) +
    if (σ i)⁻¹ v ∈ Ds i then 1 else 0)
  let H₀ : Finset (Fin n) := {v | 25 * (A * l ^ 5) < lD v}
  have hlDsum : ∑ v, lD v = 2 * T₀ := by
    simp only [lD]
    rw [sum_comm, hT₀, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_add_distrib]
    have h1 : ∑ v, (if v ∈ Ds i then 1 else 0) = #(Ds i) := by
      rw [sum_ite_mem, univ_inter, card_eq_sum_ones]
    have h2 : ∑ v, (if (σ i)⁻¹ v ∈ Ds i then 1 else 0) = #(Ds i) := by
      rw [← h1]
      exact Equiv.sum_comp (σ i)⁻¹ fun v => if v ∈ Ds i then 1 else 0
    rw [h1, h2]; ring
  have hH₀ : (#H₀ : ℝ) ≤ N := by
    refine stage_heavy hl hd' hn' hA0 hN0 hsq hsq15 hT₀' ?_
    have h2 : (#H₀ : ℝ) * (25 * (A * l ^ 5)) ≤ ((∑ v ∈ H₀, lD v : ℕ) : ℝ) := by
      push_cast
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun v hv => ((mem_filter.mp hv).2).le
    have h3 : ∑ v ∈ H₀, lD v ≤ 2 * T₀ := by
      rw [← hlDsum]; exact sum_le_sum_of_subset (subset_univ _)
    exact h2.trans (by exact_mod_cast h3)
  obtain ⟨m, m', k, c, dr, κ₁, κ', j, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14,
    q15, q16, q17⟩ := stage_numerics hl hA22 (by linarith) hn' hH₀ hlN
  have hβ : 4 * d / n = 4 * A / N := by rw [hd', hn']; field_simp
  have hZr : (#Z : ℝ) ≤ 1 := by exact_mod_cast hZ
  have hA5p : 0 < A * l ^ 5 := by positivity
  have g1 : ∀ C : Finset (Fin n), c ≤ #C → #{v | (#{p ∈ C | s(v, p) ∈ Ea} : ℝ) <
      2 * m' + 2 * (1 / l ^ 3 * (50 * (A * l ^ 5)))} ≤ κ₁ := by
    intro C hC
    have h1 := hR.low C (by
      rw [← hlq]
      refine le_trans (le_of_eq ?_) (q3.trans (by exact_mod_cast hC))
      rw [hn']; field_simp)
    rw [← hlq] at h1
    have h5 : (n : ℝ) / l ^ 8 = N := by rw [hn']; field_simp
    rw [h5] at h1
    have h2 : (#{v | (#{p ∈ C | s(v, p) ∈ Ea} : ℝ) <
        2 * m' + 2 * (1 / l ^ 3 * (50 * (A * l ^ 5)))} : ℝ) ≤ κ₁ := by
      refine le_trans ?_ (h1.trans q4)
      refine Nat.cast_le.mpr (card_le_card fun v hv => ?_)
      rw [mem_filter] at hv ⊢
      refine ⟨hv.1, lt_of_lt_of_le hv.2 (q7.trans ?_)⟩
      have h3 : A / (16 * N) = d / (16 * n) := by rw [hd', hn']; field_simp
      rw [h3]
      have h4 : (c : ℝ) ≤ #C := by exact_mod_cast hC
      gcongr
    exact_mod_cast h2
  have g2 : ∀ X Y : Finset (Fin n), κ' ≤ #X → κ' ≤ #Y →
      2 * T₀ < pairCount (fun x y => s(x, y) ∈ Ec) X Y := by
    intro X Y hX hY
    have hx : N * l ^ 2 ≤ #X := q5.trans (by exact_mod_cast hX)
    have hy : N * l ^ 2 ≤ #Y := q5.trans (by exact_mod_cast hY)
    have h0 : (n : ℝ) / l ^ 6 = N * l ^ 2 := by rw [hn']; field_simp
    have h1 := hR.close X Y (by rw [← hlq, h0]; exact hx) (by rw [← hlq, h0]; exact hy)
    have h2 : 2 * (T₀ : ℝ) < pairCount (fun x y => s(x, y) ∈ Ec) X Y := by
      refine lt_of_lt_of_le (stage_close hl hd0 hn' hN0 hsq hsq15 hT₀') (le_trans ?_ h1)
      have h3 : 0 ≤ d / (1000 * (n : ℝ)) := div_nonneg hd0.le (by linarith)
      have h4 : 0 ≤ N * l ^ 2 := mul_nonneg hN0.le (pow_nonneg hl0.le 2)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx h3) hy h4
        (mul_nonneg h3 (Nat.cast_nonneg _))
    exact_mod_cast h2
  have g3 : ∀ v ∉ H₀, 24 * (A * l ^ 5) + (lD v : ℝ) ≤ 50 * (A * l ^ 5) := by
    intro v hv
    have h1 : ¬ 25 * (A * l ^ 5) < lD v := fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
    push Not at h1
    linarith
  have g4 : ∀ v ∉ Z, (dr : ℝ) + 3 * #Z + (24 * (A * l ^ 5) + lD v) ≤ #{p | s(v, p) ∈ Ea} := by
    intro v hv
    have h1 := hdeg v hv
    have h2 : (lD v : ℝ) ≤ Λ := d4 v
    rw [hd'] at h1
    linarith
  have g5 : 100 * Real.log n ≤ 1 / l ^ 3 * (50 * (A * l ^ 5)) := by
    have h1 : 1 / l ^ 3 * (50 * (A * l ^ 5)) = 50 * (A * l ^ 2) := by field_simp
    rw [← hlq, h1]; linarith
  have g6 : 100 * Real.log n ≤ 1 / l ^ 3 * dr := by
    have h1 : A * l ^ 5 / 50 ≤ 1 / l ^ 3 * dr := by
      calc A * l ^ 5 / 50 = 1 / l ^ 3 * (A * l ^ 8 / 50) := by field_simp
        _ ≤ _ := by gcongr
    rw [← hlq]; linarith
  have g7 : dr + 3 * #Z ≤ n := by
    have h1 : (dr : ℝ) + 3 * #Z ≤ n := by rw [← hd'] at q1; linarith
    exact_mod_cast h1
  have g8 : 2 * (k * (κ₁ + #H₀)) < 2 ^ j := by
    exact_mod_cast stage_rotations hl hlq hn' hN0 q6 q11
  have g9 := stage_potential hn hl hlq hA22 (by rw [← hd']; exact hdn) (by rw [← hd']; exact ha)
  have hup := hR.upper
  rw [← hlq] at hup
  rw [← hβ] at q14 q15 q16 q17
  obtain ⟨τ, r1, r2, r3⟩ := exists_merged_family (r := a) hn (Ea := Ea) (Ec := Ec) (σ := σ)
    (Ds := Ds) (Z := Z) (H₀ := H₀) (β := 4 * d / n) (τ₀ := 48 * l) (θ := 1 / l ^ 3)
    (M := 50 * (A * l ^ 5)) (Lmax := 24 * (A * l ^ 5)) (κ₁ := κ₁) (κ' := κ') (m := m) (m' := m')
    (k := k) (j := j) (c := c) (d := dr) (T₀ := T₀) (lD := lD) hσ hσ2 hσd
    (fun i hi x h => disjoint_left.mp hWa (hσW i hi x) h)
    (fun i hi x h => disjoint_left.mp hWc (hσW i hi x) h) hR.disj d1 d3 (fun v => le_rfl) le_rfl
    hup (by positivity) (by positivity) g1 g2 g9 g3 g4
    (by positivity) (by rw [div_le_one (by positivity)]; exact one_le_pow₀ hl1)
    g5 g6 g7 q8 (q9 #Z hZr) q10 g8 q12 q13 q14 q15 q16 q17
  refine ⟨τ, r1, fun i hi x => ?_, r3⟩
  rw [mem_union, mem_union]
  rcases r2 i hi x with ⟨y, hy⟩ | h | h
  · exact .inl (hy ▸ hσW i hi y)
  · exact .inr (.inl h)
  · exact .inr (.inr h)

end MathlibExt.GraphTheory.HamiltonCyclePacking
