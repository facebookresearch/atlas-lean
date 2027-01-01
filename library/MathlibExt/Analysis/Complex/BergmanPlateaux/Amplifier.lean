/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.BergmanPlateaux.Frequencies

/-!
# Profiles with a common plateau

Iterating `x ↦ 1 - (1 - x²)²` raises a whole arc to within a prescribed tolerance of one.
Near zero the iteration decreases the profile, so its mean stays small. Subtracting this
mean and rescaling keeps the upper endpoint at one and removes frequency zero.
-/

open Real Metric Finset
open scoped ComplexConjugate

noncomputable section

namespace MathlibExt.Analysis.BergmanPlateaux

private def seed (z : ℂ) := ((1 + z.re) / 2) ^ 16

private def step (x : ℝ) := 1 - (1 - x * x) * (1 - x * x)

private def profile (n : ℕ) (z : ℂ) := step^[n] (seed z)

private theorem seed_expansion (z : ℂ) (hz : ‖z‖ = 1) :
    (seed z : ℂ) = ∑ i ∈ range 33, (Nat.choose 32 i : ℂ) / 2 ^ 32 * z ^ ((i : ℤ) - 16) := by
  have hz₀ := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have e : (((1 + z.re) / 2 : ℝ) : ℂ) = (z + 1) ^ 2 / (4 * z) := by
    have he := Complex.add_conj z
    have hc := Complex.conj_mul' z
    rw [hz] at hc
    push_cast at he hc ⊢
    field_simp
    linear_combination 2 * hc - 2 * z * he
  unfold seed
  rw [Complex.ofReal_pow, e, div_pow, ← pow_mul, mul_pow, add_pow]
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [zpow_sub₀ hz₀, zpow_natCast, show (16 : ℤ) = (16 : ℕ) by rfl, zpow_natCast]
  ring

private theorem seed_mean : circleAverage seed 0 1 ≤ 1 / 6 := by
  have hc : Continuous seed := by unfold seed; fun_prop
  have h : ((circleAverage seed 0 1 : ℝ) : ℂ) = (Nat.choose 32 16 : ℂ) / 2 ^ 32 := by
    refine (Complex.ofRealCLM.circleAverage_comp_comm
      (hc.continuousOn.circleIntegrable (c := 0) (zero_le_one : (0 : ℝ) ≤ 1))).symm.trans ?_
    refine (circleAverage_congr_sphere (f₂ := fun z : ℂ => ∑ i ∈ range 33,
      (Nat.choose 32 i : ℂ) / 2 ^ 32 * z ^ ((i : ℤ) - 16)) ?_).trans ?_
    · rw [abs_one]
      exact fun z hz => seed_expansion z (mem_sphere_zero_iff_norm.mp hz)
    · rw [mean_modes (range 33) (fun i => (Nat.choose 32 i : ℂ) / 2 ^ 32)
        (fun i => (i : ℤ) - 16)]
      simp only [show ∀ i : ℕ, (i : ℤ) - 16 = 0 ↔ i = 16 by intro i; omega, sum_ite_eq']
      rw [ite_eq_left (by decide)]
  have he : circleAverage seed 0 1 = (Nat.choose 32 16 : ℝ) / 2 ^ 32 := by
    apply Complex.ofReal_injective
    push_cast
    exact h
  rw [he, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
  exact_mod_cast (show 6 * Nat.choose 32 16 ≤ 2 ^ 32 by decide)

private theorem step_bounds {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    0 ≤ step x ∧ step x ≤ 1 ∧ (x ≤ 1 / 2 → step x ≤ x) ∧
      (7 / 8 ≤ x → 1 - step x ≤ (1 - x) / 2) := by
  unfold step
  have hx : 0 ≤ 1 - x * x := by nlinarith
  refine ⟨by nlinarith [mul_nonneg hx (mul_self_nonneg x)], by nlinarith,
    fun h => by nlinarith [sq_nonneg (x * x)], fun h => ?_⟩
  have ht : 1 - x * x ≤ 2 * (1 - x) := by nlinarith [sq_nonneg (1 - x)]
  nlinarith [pow_le_pow_left₀ hx ht 2, mul_le_mul_of_nonneg_left
    (show 1 - x ≤ 1 / 8 by linarith) (sub_nonneg.mpr h₁)]

private theorem profile_bounds (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    0 ≤ profile n z ∧ profile n z ≤ 1 ∧ (seed z ≤ 1 / 2 → profile n z ≤ seed z) ∧
      (7 / 8 ≤ seed z → 2 ^ n * (1 - profile n z) ≤ 1 / 8) := by
  induction n with
  | zero =>
    have h₀ : 0 ≤ seed z := by unfold seed; positivity
    have h₁ : seed z ≤ 1 := by
      obtain ⟨hl, hr⟩ := abs_le.mp ((Complex.abs_re_le_norm z).trans_eq hz)
      exact pow_le_one₀ (by linarith : 0 ≤ (1 + z.re) / 2) (by linarith)
    exact ⟨h₀, h₁, fun _ => le_rfl, fun h =>
      show 2 ^ 0 * (1 - seed z) ≤ 1 / 8 by linarith⟩
  | succ n ih =>
    obtain ⟨h₀, h₁, h₂, h₃⟩ := ih
    obtain ⟨ha, hb, hc, hd⟩ := step_bounds h₀ h₁
    rw [show profile (n + 1) z = step (profile n z) from Function.iterate_succ_apply' _ _ _]
    refine ⟨ha, hb, ?_, fun h => ?_⟩
    · exact fun hs => (hc ((h₂ hs).trans hs)).trans (h₂ hs)
    · have hm := h₃ h
      have hl : 7 / 8 ≤ profile n z := by
        have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n))
          (sub_nonneg.mpr h₁)
        linarith
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left (hd hl) (by positivity : 0 ≤ (2 : ℝ) ^ n)]

private theorem profile_cont (n : ℕ) : Continuous (profile n) := by
  have hs : Continuous step := by unfold step; fun_prop
  exact (hs.iterate n).comp (show Continuous seed by unfold seed; fun_prop)

private theorem profile_mean (n : ℕ) : circleAverage (profile n) 0 1 ≤ 1 / 3 := by
  have hc : Continuous seed := by unfold seed; fun_prop
  have h : circleAverage (fun z => (2 : ℝ) * seed z) 0 1 = 2 * circleAverage seed 0 1 :=
    circleAverage_fun_smul (a := (2 : ℝ)) (f := seed)
  refine (circleAverage_mono ((profile_cont n).continuousOn.circleIntegrable zero_le_one)
    ((hc.const_mul 2).continuousOn.circleIntegrable zero_le_one) ?_).trans (by linarith [seed_mean])
  rw [abs_one]
  intro z hz
  obtain ⟨h₀, h₁, h₂, _⟩ := profile_bounds n z (mem_sphere_zero_iff_norm.mp hz)
  by_cases hs : seed z ≤ 1 / 2
  · linarith [h₂ hs]
  · linarith

private theorem profile_band (n : ℕ) : ∃ b, Band (profile n) 0 (2 ^ (2 * n + 4)) b := by
  induction n with
  | zero =>
    refine ⟨_, ℕ, range 33, fun i => (Nat.choose 32 i : ℂ) / 2 ^ 32,
      fun i => (i : ℤ) - 16, ?_, le_rfl, seed_expansion⟩
    intro i hi
    rw [mem_range] at hi
    norm_num
    omega
  | succ n ih =>
    obtain ⟨b, h⟩ := ih
    have hs := (Band.const 1).add ((h.mul h).neg.mono (Nat.zero_le _) le_rfl le_rfl)
    have ht := (Band.const 1).add ((hs.mul hs).neg.mono (Nat.zero_le _) le_rfl le_rfl)
    simp only [max_eq_right (Nat.zero_le _), ← sub_eq_add_neg] at ht
    rw [show 2 * (n + 1) + 4 = 2 * n + 4 + 2 by omega, pow_add]
    rw [show profile (n + 1) = fun z => step (profile n z) from
      funext fun z => Function.iterate_succ_apply' _ _ _]
    exact ⟨_, ht.mono le_rfl (by omega) le_rfl⟩

private theorem normalized (n : ℕ) :
    ∃ Q : ℂ → ℝ, Band Q 1 (2 ^ (2 * n + 4)) (2 * (2 : ℝ) ^ (2 * n + 4) + 1) ∧
      ∀ z : ℂ, ‖z‖ = 1 → -(1 / 2) ≤ Q z ∧ Q z ≤ 1 ∧
        (7 / 8 ≤ seed z → 2 ^ n * (1 - Q z) ≤ 1) := by
  let m := circleAverage (profile n) 0 1
  let Q := fun z => (1 - m)⁻¹ * (profile n z - m)
  have hm : m ≤ 1 / 3 := profile_mean n
  have hm' : 0 < 1 - m := by linarith
  have hc := profile_cont n
  have he (z : ℂ) : (1 - m) * Q z = profile n z - m := mul_inv_cancel_left₀ hm'.ne' _
  have hb (z : ℂ) (hz : ‖z‖ = 1) : -(1 / 2) ≤ Q z ∧ Q z ≤ 1 ∧
      (7 / 8 ≤ seed z → 2 ^ n * (1 - Q z) ≤ 1) := by
    obtain ⟨ha, h₁, _, hh⟩ := profile_bounds n z hz
    refine ⟨(mul_le_mul_iff_right₀ hm').mp (by linarith [he z]),
      (mul_le_mul_iff_right₀ hm').mp (by linarith [he z]), fun h => ?_⟩
    apply (mul_le_mul_iff_right₀ hm').mp
    linarith [congrArg (fun x => (2 : ℝ) ^ n * x) (he z), hh h]
  refine ⟨Q, ?_, hb⟩
  have hz : circleAverage Q 0 1 = 0 := by
    have hh : circleAverage Q 0 1 = (1 - m)⁻¹ * circleAverage (fun z => profile n z - m) 0 1 :=
      circleAverage_fun_smul (a := (1 - m)⁻¹) (f := fun z => profile n z - m)
    rw [hh, circleAverage_fun_sub (hc.continuousOn.circleIntegrable zero_le_one)
      (continuousOn_const.circleIntegrable zero_le_one), circleAverage_const, show
      circleAverage (profile n) 0 1 = m from rfl, sub_self, mul_zero]
  obtain ⟨b, h⟩ := profile_band n
  have hQ := (Band.const (1 - m)⁻¹).mul (h.add (Band.const m).neg)
  simp only [Nat.sub_zero, Nat.zero_add, max_eq_left (Nat.zero_le _), ← sub_eq_add_neg] at hQ
  have hr := hQ.regroup (by fun_prop) hz (fun z h =>
    abs_le.mpr ⟨by linarith [(hb z h).1], (hb z h).2.1⟩)
  push_cast at hr
  exact hr

/-- There is a continuous weight taking values in `[0,1/2]` on the unit circle and
positive at one. For every natural `n` there is a real profile with frequencies between
one and `2^(8n+4)` in absolute value and coefficient cost at most twice that upper bound
plus one. Its values on the unit circle lie in `[-1/2,1]` and are within `1/16^n` of one
wherever the weight is positive. -/
public theorem plateaux :
    ∃ u : ℂ → ℝ, Continuous u ∧ (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ u z ∧ u z ≤ 1 / 2) ∧ 0 < u 1 ∧
      ∀ n : ℕ, ∃ Q : ℂ → ℝ, Band Q 1 (2 ^ (8 * n + 4)) (2 * (2 : ℝ) ^ (8 * n + 4) + 1) ∧
        ∀ z : ℂ, ‖z‖ = 1 → -(1 / 2) ≤ Q z ∧ Q z ≤ 1 ∧
          (0 < u z → 16 ^ n * (1 - Q z) ≤ 1) := by
  refine ⟨fun z => max 0 (seed z - 7 / 8), by unfold seed; fun_prop, ?_, ?_, ?_⟩
  · intro z hz
    have h : seed z ≤ 1 := (profile_bounds 0 z hz).2.1
    exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
  · norm_num [seed]
  · intro n
    obtain ⟨Q, hQ, h⟩ := normalized (4 * n)
    rw [show 2 * (4 * n) + 4 = 8 * n + 4 by omega] at hQ
    refine ⟨Q, hQ, fun z hz => ⟨(h z hz).1, (h z hz).2.1, fun hw => ?_⟩⟩
    have hseed : 7 / 8 ≤ seed z := by
      by_contra! hlt
      exact hw.not_ge (max_le le_rfl (by linarith))
    simpa only [pow_mul, show (2 : ℝ) ^ 4 = 16 by norm_num] using (h z hz).2.2 hseed

end MathlibExt.Analysis.BergmanPlateaux
