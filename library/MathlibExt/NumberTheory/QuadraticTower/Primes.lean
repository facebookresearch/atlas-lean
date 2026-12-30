/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib

/-!
# Many small primes congruent to one modulo eight
-/

@[expose] public section

open NumberField Module Finset
open scoped Pointwise ComplexConjugate

namespace NumberField.QuadraticTower.Internal

/- Many small primes `≡ 1 (mod 8)`. For every `s₀` there is a set `S` of at least `s₀`
primes `≡ 1 (mod 8)` with `100 (⌊log₂ ℓ⌋ + 1) ≤ #S` for every `ℓ ∈ S`. -/
theorem exists_many_small_primes_one_mod_eight (s₀ : ℕ) :
    ∃ S : Finset ℕ, s₀ ≤ #S ∧ (∀ ℓ ∈ S, ℓ.Prime ∧ ℓ % 8 = 1) ∧
      ∀ ℓ ∈ S, 100 * (Nat.log 2 ℓ + 1) ≤ #S := by
  classical
  by_contra hcon
  push Not at hcon
  set Sm : ℕ → Finset ℕ := fun m => (Finset.range (2 ^ m)).filter fun p => p.Prime ∧ p % 8 = 1
    with hSm
  have hsmall : ∀ m, s₀ ≤ m → #(Sm m) < 100 * m := by
    intro m hm
    by_contra h
    push Not at h
    obtain ⟨ℓ, hℓ, hlt⟩ := hcon (Sm m) (by omega) (fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2)
    have hℓm : ℓ < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1
    have hℓ0 : ℓ ≠ 0 := (Finset.mem_filter.mp hℓ).2.1.ne_zero
    have hlog : Nat.log 2 ℓ < m := Nat.log_lt_of_lt_pow hℓ0 hℓm
    omega
  set B := #(Sm s₀) with hB
  have hbound : ∀ m, #(Sm m) ≤ 100 * m + B := by
    intro m
    rcases le_or_gt s₀ m with h | h
    · have := hsmall m h
      omega
    · have hsub : Sm m ⊆ Sm s₀ := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨hp.1.trans_le (Nat.pow_le_pow_right (by norm_num) h.le), hp.2⟩
      have := Finset.card_le_card hsub
      omega
  -- the comparison series
  set a' : ℕ → ℝ := fun n => if n.Prime ∧ n % 8 = 1 then Real.log n / n else 0 with ha'
  have ha'0 : ∀ n, 0 ≤ a' n := by
    intro n
    simp only [ha']
    split_ifs with h
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.1.one_lt.le)) (Nat.cast_nonneg n)
    · exact le_rfl
  set G : ℕ → ℝ := fun m => ((100 * (m + 1) + B : ℕ) : ℝ) * (m + 1) * (1 / 2) ^ m with hG
  have hG0 : ∀ m, 0 ≤ G m := fun m => by positivity
  have hGsum : Summable G := by
    have h2 : Summable fun m : ℕ => ((m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
    have h1 : Summable fun m : ℕ => ((m : ℝ) ^ 1 * (1 / 2 : ℝ) ^ m) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num)
    have h0 : Summable fun m : ℕ => ((m : ℝ) ^ 0 * (1 / 2 : ℝ) ^ m) :=
      summable_pow_mul_geometric_of_norm_lt_one 0 (by norm_num)
    have hcomb := ((h2.mul_left (100 : ℝ)).add (h1.mul_left (200 + (B : ℝ)))).add
      (h0.mul_left (100 + (B : ℝ)))
    refine hcomb.congr fun m => ?_
    simp only [hG]
    push_cast
    ring
  -- dyadic blocks
  have hblock : ∀ M, ∑ n ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)), a' n ≤ G M := by
    intro M
    have hterm : ∀ n ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
        a' n ≤ (if n ∈ Sm (M + 1) then ((M : ℝ) + 1) * (1 / 2) ^ M else 0) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hnpos : (0 : ℝ) < n := by
        have : 0 < 2 ^ M := by positivity
        exact_mod_cast (show 0 < n by omega)
      simp only [ha']
      split_ifs with h1 h2
      · -- `log n / n ≤ (M + 1) / 2 ^ M`
        have hlog : Real.log n ≤ ((M : ℝ) + 1) := by
          have h3 : (n : ℝ) < 2 ^ (M + 1) := by exact_mod_cast hn.2
          have h4 : Real.log n < (M + 1) * Real.log 2 := by
            rw [← Real.log_rpow (by norm_num)]
            apply Real.log_lt_log hnpos
            rw [show ((M : ℝ) + 1) = ((M + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
            exact h3
          have h5 : Real.log 2 < 1 := by
            have := Real.log_two_lt_d9
            linarith
          have h6 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h1.1.one_lt.le)
          nlinarith
        have hn2 : (2 : ℝ) ^ M ≤ n := by exact_mod_cast hn.1
        have hpow : (1 / 2 : ℝ) ^ M = 1 / 2 ^ M := by rw [one_div_pow]
        rw [hpow, div_le_iff₀ hnpos]
        calc Real.log n ≤ (M : ℝ) + 1 := hlog
          _ = ((M : ℝ) + 1) * (1 / 2 ^ M) * 2 ^ M := by field_simp
          _ ≤ ((M : ℝ) + 1) * (1 / 2 ^ M) * n := by gcongr
      · exfalso
        apply h2
        rw [hSm, Finset.mem_filter, Finset.mem_range]
        exact ⟨hn.2, h1⟩
      · positivity
      · exact le_rfl
    calc ∑ n ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)), a' n
        ≤ ∑ n ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
          (if n ∈ Sm (M + 1) then ((M : ℝ) + 1) * (1 / 2) ^ M else 0) := Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ Finset.range (2 ^ (M + 1)),
          (if n ∈ Sm (M + 1) then ((M : ℝ) + 1) * (1 / 2) ^ M else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro n hn
        rw [Finset.mem_Ico] at hn
        exact Finset.mem_range.mpr hn.2
      _ = #(Sm (M + 1)) * (((M : ℝ) + 1) * (1 / 2) ^ M) := by
        have hsub : Sm (M + 1) ⊆ Finset.range (2 ^ (M + 1)) := Finset.filter_subset _ _
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul]
      _ ≤ G M := by
        simp only [hG]
        have h1 := hbound (M + 1)
        have h2 : ((#(Sm (M + 1)) : ℕ) : ℝ) ≤ ((100 * (M + 1) + B : ℕ) : ℝ) := by exact_mod_cast h1
        have h3 : 0 ≤ ((M : ℝ) + 1) * (1 / 2) ^ M := by positivity
        calc ((#(Sm (M + 1)) : ℕ) : ℝ) * (((M : ℝ) + 1) * (1 / 2) ^ M)
            ≤ ((100 * (M + 1) + B : ℕ) : ℝ) * (((M : ℝ) + 1) * (1 / 2) ^ M) :=
              mul_le_mul_of_nonneg_right h2 h3
          _ = _ := by ring
  have hpartial : ∀ M, ∑ n ∈ Finset.range (2 ^ M), a' n ≤ ∑ m ∈ Finset.range M, G m := by
    intro M
    induction M with
    | zero =>
      simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
        Finset.sum_empty]
      simp [ha']
    | succ M ih =>
      rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right
        (by norm_num) (Nat.le_succ M))]
      exact add_le_add ih (hblock M)
  have hsum : Summable a' := by
    refine summable_of_sum_range_le ha'0 (c := ∑' m, G m) fun N => ?_
    calc ∑ n ∈ Finset.range N, a' n ≤ ∑ n ∈ Finset.range (2 ^ N), a' n := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ha'0 _
          exact Finset.range_subset_range.mpr (Nat.lt_two_pow_self).le
      _ ≤ ∑ m ∈ Finset.range N, G m := hpartial N
      _ ≤ ∑' m, G m := hGsum.sum_le_tsum _ fun m _ => hG0 m
  apply ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div (q := 8) (a := 1)
    isUnit_one
  refine hsum.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · split_ifs
    · exact div_nonneg (Set.indicator_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) _)
        (Nat.cast_nonneg n)
    · simp
  · simp only [ha']
    split_ifs with h1 h2 h2
    · exact div_le_div_of_nonneg_right (by
        simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply]
        split_ifs
        · rw [ArithmeticFunction.vonMangoldt_apply_prime h1]
        · exact Real.log_nonneg (by exact_mod_cast h1.one_lt.le)) (Nat.cast_nonneg n)
    · simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply]
      split_ifs with h3
      · exfalso
        apply h2
        refine ⟨h1, ?_⟩
        have h4 : ((n : ℕ) : ZMod 8) = ((1 : ℕ) : ZMod 8) := by simpa using h3
        rw [ZMod.natCast_eq_natCast_iff'] at h4
        simpa using h4
      · simp
    · exact absurd h2.1 h1
    · simp

end NumberField.QuadraticTower.Internal
