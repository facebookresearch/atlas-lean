/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Choosing the two point weights

A short proportional interval for `P` puts the remaining weight `Q` between
`9P/4` and `11P/4`. Choose the residue of `P` separately at 2, 3, 5 and 7,
then compare two values of the sum of logarithms of primes in this class.
-/

namespace MathlibExt.Combinatorics.ErdosLovaszCoverFamily

open Filter Finset Topology

private theorem prime_interval {a : ℕ} (ha : a.Coprime 3360) :
    ∀ᶠ n : ℕ in atTop, ∃ P : ℕ, P.Prime ∧ P ≡ a [MOD 3360] ∧ 4 * n < 55 * P ∧
      53 * P ≤ 4 * n := by
  let primes := fun x : ℝ ↦ {p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ a [MOD 3360]}
  let θ := fun x ↦ ∑ p ∈ primes x, Real.log p
  have limit (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n : ℕ ↦ θ (c * n) / n) atTop (𝓝 ((Nat.totient 3360 : ℝ)⁻¹ * c)) := by
    have ht := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop ha).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    refine (ht.mul_const c).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    change θ (c * n) / (c * n) * c = _
    field_simp
  have ht := (limit (4 / 55) (by norm_num)).eventually_lt (limit (4 / 53) (by norm_num))
    (mul_lt_mul_of_pos_left (by norm_num) (inv_pos.mpr (by
      exact_mod_cast Nat.totient_pos.mpr (show 0 < 3360 by decide))))
  filter_upwards [ht, eventually_gt_atTop 0] with n h hn
  by_contra! hbad
  have sub : primes (4 / 53 * n) ⊆ primes (4 / 55 * n) := by
    intro p hp
    obtain ⟨hp', ha'⟩ := mem_filter.mp hp
    obtain ⟨h₀, h₁⟩ := mem_Ioc.mp hp'
    have h₂ := (Nat.le_floor_iff (by positivity)).mp h₁
    have h₃ : 53 * p ≤ 4 * n := by
      exact_mod_cast (show 53 * (p : ℝ) ≤ 4 * n by linarith)
    have h₄ : 55 * p ≤ 4 * n := le_of_not_gt fun h' ↦ (hbad p ha'.1 ha'.2 h').not_ge h₃
    have h₅ : 55 * (p : ℝ) ≤ 4 * n := by exact_mod_cast h₄
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₀, Nat.le_floor (by linarith)⟩, ha'⟩
  refine h.not_ge (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg sub ?_)
    (Nat.cast_nonneg _))
  intro p hp _
  exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le)

private theorem residue (n : ℕ) :
    ∃ a < 3360, a.Coprime 3360 ∧ ∀ P Q : ℕ, P ≡ a [MOD 3360] → n = 11 * P + Q →
      ∃ M : ℕ, M.Coprime 210 ∧ (Q = M ∨ Q = 16 * M) := by
  let r := fun m : ℕ ↦ if n % m = 11 % m then 2 else 1
  -- Since 3 is inverse to 11 modulo 32, odd orders give Q ≡ 16 (mod 32).
  let b := if n % 2 = 0 then 1 else 3 * (n + 16)
  let u := Nat.chineseRemainder (show Nat.Coprime 3 5 by decide) (r 3) (r 5)
  let v := Nat.chineseRemainder (show Nat.Coprime 15 7 by decide) u.val (r 7)
  let a := Nat.chineseRemainder (show Nat.Coprime 32 105 by decide) b v.val
  have hv : a.val ≡ u.val [MOD 15] :=
    (a.property.2.of_dvd (by decide : 15 ∣ 105)).trans v.property.1
  have h₃ := (hv.of_dvd (by decide : 3 ∣ 15)).trans u.property.1
  have h₅ := (hv.of_dvd (by decide : 5 ∣ 15)).trans u.property.2
  have h₇ := (a.property.2.of_dvd (by decide : 7 ∣ 105)).trans v.property.2
  have h₂ := a.property.1
  refine ⟨a.val, Nat.chineseRemainder_lt_mul (by decide : Nat.Coprime 32 105) b v.val
    (by decide) (by decide), ?_, ?_⟩
  · rw [show 3360 = 2 ^ 5 * (3 * (5 * 7)) by decide, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    refine ⟨Nat.Coprime.pow_right _ ?_, ?_, ?_, ?_⟩
    · rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      unfold Nat.ModEq b at h₂
      split at h₂ <;> omega
    · rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd, h₃.dvd_iff (dvd_refl _)]
      unfold r
      split <;> decide
    · rw [Nat.coprime_comm, Nat.prime_five.coprime_iff_not_dvd, h₅.dvd_iff (dvd_refl _)]
      unfold r
      split <;> decide
    · rw [Nat.coprime_comm, Nat.prime_seven.coprime_iff_not_dvd, h₇.dvd_iff (dvd_refl _)]
      unfold r
      split <;> decide
  intro P Q hP hn
  have hQ : Q.Coprime 105 := by
    rw [show 105 = 3 * (5 * 7) by decide, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
      have h := (hP.of_dvd (by decide : 3 ∣ 3360)).trans h₃
      unfold Nat.ModEq r at h
      split at h <;> omega
    · rw [Nat.coprime_comm, Nat.prime_five.coprime_iff_not_dvd]
      have h := (hP.of_dvd (by decide : 5 ∣ 3360)).trans h₅
      unfold Nat.ModEq r at h
      split at h <;> omega
    · rw [Nat.coprime_comm, Nat.prime_seven.coprime_iff_not_dvd]
      have h := (hP.of_dvd (by decide : 7 ∣ 3360)).trans h₇
      unfold Nat.ModEq r at h
      split at h <;> omega
  have hpar : ¬2 ∣ Q ∨ (Q = 16 * (Q / 16) ∧ ¬2 ∣ Q / 16) := by
    have h := (hP.of_dvd (by decide : 32 ∣ 3360)).trans h₂
    unfold Nat.ModEq b at h
    split at h <;> omega
  rw [show 210 = 2 * 105 by decide]
  rcases hpar with h | ⟨he, h⟩
  · exact ⟨Q, Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h).symm, hQ⟩, Or.inl rfl⟩
  · have hd : Q / 16 ∣ Q := ⟨16, he.trans (Nat.mul_comm _ _)⟩
    exact ⟨Q / 16, Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h).symm, hQ.of_dvd_left hd⟩, Or.inr he⟩

/-- Every sufficiently large natural number `n` is `11P + Q`, with `P` a prime of at least
`10000`, `9P ≤ 4Q < 11P`, and `Q` either `M` or `16M` for some `M` coprime to `210`. -/
public theorem prime_sizes :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ P Q M : ℕ, n = 11 * P + Q ∧ P.Prime ∧ 10000 ≤ P ∧
      9 * P ≤ 4 * Q ∧ 4 * Q < 11 * P ∧ M.Coprime 210 ∧ (Q = M ∨ Q = 16 * M) := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ a ∈ {a : ℕ | a < 3360 ∧ a.Coprime 3360},
      ∃ P : ℕ, P.Prime ∧ P ≡ a [MOD 3360] ∧ 4 * n < 55 * P ∧ 53 * P ≤ 4 * n := by
    have hf : {a : ℕ | a < 3360 ∧ a.Coprime 3360}.Finite :=
      (Set.finite_Iio 3360).subset fun _ h ↦ h.1
    apply (eventually_all_finite hf).mpr
    exact fun _ ha ↦ prime_interval ha.2
  apply eventually_atTop.mp
  filter_upwards [h, eventually_ge_atTop 140000] with n hn hn'
  obtain ⟨a, ha, hc, he⟩ := residue n
  obtain ⟨P, hp, hP, h₁, h₂⟩ := hn a ⟨ha, hc⟩
  have hQ : n = 11 * P + (n - 11 * P) := by omega
  obtain ⟨M, hM, hm⟩ := he P _ hP hQ
  exact ⟨P, _, M, hQ, hp, by omega, by omega, by omega, hM, hm⟩

end MathlibExt.Combinatorics.ErdosLovaszCoverFamily
