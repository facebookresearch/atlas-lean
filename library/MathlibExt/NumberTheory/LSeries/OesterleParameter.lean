/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Oesterlé's parameter `U`

Oesterlé chooses `U = (√d / 2)^{1/m}`, where `m` is the least integer `m ≥ 1` with
`m² + m ≥ h/2`, except that `m = 3/2` when `h = 4`. This file defines `m` and `U`
(`MetaMathlibExt.OesterleFundamentalIdentity.oesterleM`,
`MetaMathlibExt.OesterleFundamentalIdentity.oesterleU`), shows that the integer `m` is the least
admissible one (`MetaMathlibExt.OesterleFundamentalIdentity.isLeast_oesterleMNat`), and proves the
properties used in his Lemme 1 (`MetaMathlibExt.OesterleFundamentalIdentity.oesterleM_spec`).
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

-- An `m ≥ 1` with `h ≤ 2(m² + m)` exists.
private lemma exists_oesterleM (h : ℕ) : ∃ m : ℕ, 1 ≤ m ∧ h ≤ 2 * (m ^ 2 + m) :=
  ⟨h + 1, by omega, by nlinarith⟩

/-- The least integer `m ≥ 1` with `m² + m ≥ h/2`, that is `h ≤ 2(m² + m)`
(`isLeast_oesterleMNat`). -/
noncomputable def oesterleMNat (h : ℕ) : ℕ :=
  Nat.find (⟨h + 1, by omega, by nlinarith⟩ : ∃ m : ℕ, 1 ≤ m ∧ h ≤ 2 * (m ^ 2 + m))

/-- Oesterlé's exponent `m`: the integer `oesterleMNat h` if `h ≠ 4`, and `3/2` if `h = 4`. -/
noncomputable def oesterleM (h : ℕ) : ℝ := if h = 4 then 3 / 2 else oesterleMNat h

/-- Oesterlé's parameter `U = (√d / 2)^{1/m}`, with `m = oesterleM h`. -/
noncomputable def oesterleU (d h : ℕ) : ℝ := (√d / 2) ^ (1 / oesterleM h)

-- `oesterleMNat h` is the least `m ≥ 1` with `h ≤ 2(m² + m)`.
theorem isLeast_oesterleMNat (h : ℕ) :
    IsLeast {m : ℕ | 1 ≤ m ∧ h ≤ 2 * (m ^ 2 + m)} (oesterleMNat h) :=
  ⟨Nat.find_spec (exists_oesterleM h), fun _ hm ↦ Nat.find_min' (exists_oesterleM h) hm⟩

-- The defining property of `oesterleMNat`.
private lemma oesterleMNat_spec (h : ℕ) :
    1 ≤ oesterleMNat h ∧ h ≤ 2 * (oesterleMNat h ^ 2 + oesterleMNat h) :=
  (isLeast_oesterleMNat h).1

-- `2(m² + m) < 4^m` for `m ≥ 2`.
private lemma two_mul_sq_lt_four_pow (m : ℕ) (hm : 2 ≤ m) : 2 * (m ^ 2 + m) < 4 ^ m := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · obtain rfl : n = 1 := by omega
      norm_num
    · have := ih hn
      calc 2 * ((n + 1) ^ 2 + (n + 1)) ≤ 4 * (2 * (n ^ 2 + n)) := by nlinarith
        _ < 4 * 4 ^ n := Nat.mul_lt_mul_of_pos_left this (by norm_num)
        _ = 4 ^ (n + 1) := by rw [pow_succ, mul_comm]

/-- **Oesterlé's parameter `U`.** For a natural number `h` let `m` be the least integer
`m ≥ 1` with `m² + m ≥ h/2` if `h ≠ 4`, and `m = 3/2` if `h = 4` (`oesterleM h`), let
`m' = ⌊m⌋`, and for a natural number `d` let `U = (√d / 2)^{1/m}` (`oesterleU d h`). Then
1. `m ≥ 1`;
2. `h < 2m'² + 2m' + 1`;
3. if `d > 4`, then `U > 1` and `U^{m'} ≤ √d / 2`;
4. every natural number `T` with `2^{T - 1} ≤ h` satisfies `T ≤ 2m`.

Item 2 is the inequality contradicted in part 1 of Oesterlé's Lemme 1, item 3 bounds the
products `p^ℓ p'^{ℓ'}` with `ℓ + ℓ' ≤ m'` there, and item 4 is used in part 3 with `T` the
number of prime divisors of `d` (recomputed: for `h = 4`, `T ≤ 3`; for `h ≠ 4` and `m = 1`,
`h ≤ 3` and `T ≤ 2`; for `m ≥ 2`, `2^{T-1} ≤ h ≤ 2m² + 2m < 2^{2m}`).

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, the choice of `U` and the proof of
Lemme 1 (p. 318). -/
theorem oesterleM_spec (h : ℕ) :
    1 ≤ oesterleM h ∧
      h < 2 * ⌊oesterleM h⌋₊ ^ 2 + 2 * ⌊oesterleM h⌋₊ + 1 ∧
      (∀ d : ℕ, 4 < d → 1 < oesterleU d h ∧ oesterleU d h ^ ⌊oesterleM h⌋₊ ≤ √d / 2) ∧
      ∀ T : ℕ, 2 ^ (T - 1) ≤ h → (T : ℝ) ≤ 2 * oesterleM h := by
  obtain ⟨hm1, hmh⟩ := oesterleMNat_spec h
  have hfloor : ⌊oesterleM h⌋₊ = if h = 4 then 1 else oesterleMNat h := by
    unfold oesterleM
    split_ifs with h4
    · rw [Nat.floor_eq_iff (by norm_num)]; norm_num
    · exact Nat.floor_natCast _
  have hM1 : 1 ≤ oesterleM h := by
    unfold oesterleM
    split_ifs
    · norm_num
    · exact_mod_cast hm1
  refine ⟨hM1, ?_, ?_, ?_⟩
  · rw [hfloor]
    split_ifs with h4
    · omega
    · omega
  · intro d hd
    have hd' : (4 : ℝ) < d := by exact_mod_cast hd
    have hs : 1 < √(d : ℝ) / 2 := by
      rw [lt_div_iff₀ (by norm_num), one_mul, Real.lt_sqrt (by norm_num)]
      linarith
    have hM0 : 0 < oesterleM h := by linarith
    have hU : 1 < oesterleU d h :=
      Real.one_lt_rpow hs (by positivity)
    refine ⟨hU, ?_⟩
    have hfl : (⌊oesterleM h⌋₊ : ℝ) ≤ oesterleM h := Nat.floor_le (by linarith)
    calc oesterleU d h ^ ⌊oesterleM h⌋₊ = oesterleU d h ^ (⌊oesterleM h⌋₊ : ℝ) :=
          (Real.rpow_natCast _ _).symm
      _ ≤ oesterleU d h ^ oesterleM h := Real.rpow_le_rpow_of_exponent_le hU.le hfl
      _ = √d / 2 := by
          unfold oesterleU
          rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hM0.ne', Real.rpow_one]
  · intro T hTh
    unfold oesterleM
    split_ifs with h4
    · -- `2^{T-1} ≤ 4` gives `T ≤ 3`
      subst h4
      have : T - 1 ≤ 2 := by
        by_contra hc
        have : 2 ^ 3 ≤ 2 ^ (T - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have : (T : ℝ) ≤ 3 := by exact_mod_cast (show T ≤ 3 by omega)
      linarith
    · set m := oesterleMNat h
      have hlt : h < 4 ^ m := by
        rcases Nat.lt_or_ge m 2 with hm2 | hm2
        · have : m = 1 := by omega
          rw [this] at hmh ⊢
          omega
        · exact lt_of_le_of_lt hmh (two_mul_sq_lt_four_pow m hm2)
      have h4m : 2 ^ (T - 1) < 4 ^ m := lt_of_le_of_lt hTh hlt
      rw [show (4 : ℕ) ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num] at h4m
      have : T - 1 < 2 * m := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h4m
      have : T ≤ 2 * m := by omega
      exact_mod_cast this

end OesterleFundamentalIdentity
end MetaMathlibExt
