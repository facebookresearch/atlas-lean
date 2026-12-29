/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.SieveWeights
public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.FieldSimp

/-!
# Periodic sums over multiples

Let `D` and `q` be positive. If `D * q ∣ N`, the sum of a primitive additive character
modulo `q` over multiples of `D` in `(0,N]` vanishes unless `q ∣ D`, when it is `N / D`.
For arbitrary `N` the error is at most `q`. If `D` and `q` are coprime, the count in
any one residue class differs from `N / (D q)` by at most one.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Finset

variable {q D : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]

private theorem sum_multiples (N : ℕ) (hD : 0 < D) (f : ℕ → M) :
    ∑ n ∈ Ioc 0 N, (if D ∣ n then f n else 0) =
      ∑ m ∈ Ioc 0 (N / D), f (m * D) := by
  rw [← sum_filter]
  symm
  refine sum_bij' (fun m _ => m * D) (fun n _ => n / D) ?_ ?_
    (fun m _ => Nat.mul_div_cancel m hD)
    (fun n hn => Nat.div_mul_cancel (mem_filter.mp hn).2) (fun _ _ => rfl)
  · intro m hm
    obtain ⟨h, h'⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos h hD, (Nat.le_div_iff_mul_le hD).mp h'⟩,
      dvd_mul_left _ _⟩
  · intro n hn
    obtain ⟨h, hd⟩ := mem_filter.mp hn
    obtain ⟨h, h'⟩ := mem_Ioc.mp h
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h hd) hD, Nat.div_le_div_right h'⟩

private theorem sum_period (a : ℕ) (f : ZMod q → M) :
    ∑ m ∈ Ioc a (a + q), f m = ∑ x, f x := by
  refine sum_bij' (fun m _ => (m : ZMod q))
    (fun x _ => a + (x - (a : ZMod q) - 1).val + 1) (by simp) ?_ ?_ ?_ (by simp)
  · intro x _
    have h := (x - (a : ZMod q) - 1).val_lt
    rw [mem_Ioc]; omega
  · intro m hm
    obtain ⟨h, h'⟩ := mem_Ioc.mp hm
    have he : (m : ZMod q) - a - 1 = ↑(m - a - 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [he, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro x _
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    abel

private theorem sum_periods (k : ℕ) (f : ZMod q → M) :
    ∑ m ∈ Ioc 0 (k * q), f m = k • ∑ x, f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← sum_Ioc_consecutive _ (Nat.zero_le (k * q)) (Nat.le_add_right _ q),
      ih, sum_period, succ_nsmul]

/-- For positive coprime `D` and `q`, the count of multiples of `D` in `(0,N]` in any given
residue class modulo `q` differs from `N / (D q)` by at most one. -/
theorem class_discrepancy (a : ZMod q) (N : ℕ) (h : D.Coprime q) (hD : 0 < D) :
    |(∑ n ∈ Ioc 0 N, if D ∣ n then (if (n : ZMod q) = a then (1 : ℝ) else 0) else 0) -
      (N : ℝ) / D / q| ≤ 1 := by
  let f := fun x : ZMod q => if x * D = a then (1 : ℝ) else 0
  have hu : ∑ x, f x = 1 := by
    obtain ⟨u, he⟩ := (ZMod.isUnit_iff_coprime D q).mpr h
    unfold f
    rw [← he]
    exact (Equiv.sum_comp u.mulRight (fun x => if x = a then (1 : ℝ) else 0)).trans (by simp)
  rw [sum_multiples N hD (fun n => if (n : ZMod q) = a then (1 : ℝ) else 0)]
  simp only [Nat.cast_mul]
  change |(∑ m ∈ Ioc 0 (N / D), f m) - _| ≤ _
  let k := N / D / q
  have le (x y : ℕ) (hxy : x ≤ y) : ∑ m ∈ Ioc 0 x, f m ≤ ∑ m ∈ Ioc 0 y, f m :=
    sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hxy)
      fun m _ _ => by unfold f; split <;> norm_num
  have hl := le _ _ (Nat.div_mul_le_self (N / D) q)
  have hq : 0 < q := NeZero.pos q
  have hh := le (N / D) ((k + 1) * q) (by rw [Nat.succ_mul]; exact (Nat.lt_div_mul_add hq).le)
  rw [sum_periods, hu, nsmul_eq_mul, mul_one] at hl hh
  have hi : (k : ℝ) ≤ (N : ℝ) / D / q :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right Nat.cast_div_le (by positivity))
  have hj : (N : ℝ) / D / q < k + 1 := by
    rw [div_div, div_lt_iff₀ (by positivity)]
    exact_mod_cast (Nat.div_lt_iff_lt_mul (Nat.mul_pos hD hq)).mp
      (show N / (D * q) < k + 1 by rw [← Nat.div_div_eq_div_mul]; exact Nat.lt_succ_self k)
  rw [Nat.cast_add, Nat.cast_one] at hh
  rw [abs_le]
  constructor <;> linarith

variable {ψ : AddChar (ZMod q) ℂ}

/-- For positive `D` and `q` with `D * q ∣ N`, the sum of a primitive additive character modulo
`q` over multiples of `D` in `(0,N]` is `N / D` if `q ∣ D` and zero otherwise. -/
theorem phase_multiples_exact (hψ : ψ.IsPrimitive) (N : ℕ) (hD : 0 < D)
    (h : D * q ∣ N) :
    (∑ n ∈ Ioc 0 N, if D ∣ n then ψ n else 0) =
      if q ∣ D then (N : ℂ) / D else 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [sum_multiples _ hD (fun n => ψ n), mul_assoc, Nat.mul_div_cancel_left _ hD,
    mul_comm q k]
  simp only [Nat.cast_mul]
  rw [sum_periods k (fun x => ψ (x * (D : ZMod q))), AddChar.sum_mulShift _ hψ,
    ZMod.card, nsmul_eq_mul]
  by_cases hd : q ∣ D
  · simp only [(ZMod.natCast_eq_zero_iff D q).mpr hd, ↓reduceIte, hd]
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast hD.ne' : (D : ℂ) ≠ 0)]
  · simp [hd, ZMod.natCast_eq_zero_iff]

/-- For positive `D` and `q`, the sum of a primitive additive character modulo `q` over multiples
of `D` in `(0,N]` differs in norm by at most `q` from `N / D` if `q ∣ D`, and from zero
otherwise. -/
theorem phase_multiples (hψ : ψ.IsPrimitive) (N : ℕ) (hD : 0 < D) :
    ‖(∑ n ∈ Ioc 0 N, if D ∣ n then ψ n else 0) -
      (if q ∣ D then (N : ℂ) / D else 0)‖ ≤ q := by
  have hq : 0 < q := NeZero.pos q
  by_cases hd : q ∣ D
  · rw [ite_eq_left hd, sum_multiples _ hD (fun n => ψ n)]
    simp only [Nat.cast_mul, (ZMod.natCast_eq_zero_iff D q).mpr hd, mul_zero,
      AddChar.map_zero_eq_one, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one]
    have h : |((N / D : ℕ) : ℝ) - (N : ℝ) / D| ≤ 1 := by
      rw [abs_le]
      have hu : (N : ℝ) / D < ↑(N / D) + (1 : ℝ) := by
        rw [div_lt_iff₀ (by positivity), add_mul, one_mul]
        exact_mod_cast Nat.lt_div_mul_add hD
      constructor <;> linarith [show ((N / D : ℕ) : ℝ) ≤ (N : ℝ) / D from Nat.cast_div_le]
    have he : (1 : ℝ) ≤ q := by exact_mod_cast hq
    rw [← Real.norm_eq_abs, ← Complex.norm_real] at h
    push_cast at h
    exact h.trans he
  · rw [ite_eq_right hd, sub_zero, sum_multiples _ hD (fun n => ψ n)]
    let k := N / D / q
    have h : ∑ m ∈ Ioc 0 (k * q), ψ ↑(m * D) = 0 := by
      simp only [Nat.cast_mul]
      rw [sum_periods k (fun x => ψ (x * (D : ZMod q))), AddChar.sum_mulShift _ hψ]
      simp [ZMod.natCast_eq_zero_iff, hd]
    rw [← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.div_mul_le_self (N / D) q),
      h, zero_add]
    refine (norm_sum_le _ _).trans ?_
    simp only [AddChar.norm_apply, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
    exact_mod_cast (show N / D - k * q ≤ q by
      have : N / D < k * q + q := Nat.lt_div_mul_add hq
      omega)

end MetaMathlibExt.SemigroupPrimes
