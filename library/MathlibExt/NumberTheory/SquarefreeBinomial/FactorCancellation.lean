/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.NumberTheory.SquarefreeBinomial.UniformDifferenceBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocal phases on product intervals

For factors `x ≤ 2√P` we need cancellation both on a line `xy` and
between two different lines. The second phase has the additional factor
`1 - (x/x')^d`, which is at least `1/x'` for positive integers `x < x'`.
-/

public section

open Finset Filter Real
open scoped FourierTransform ComplexConjugate

namespace MathlibExt.NumberTheory.SquarefreeBinomial

/-- For each first factor `1 ≤ x ≤ M`, the sum of `z(xy)` on any integer
subinterval of `P < xy ≤ 2P` has norm at most `(P/x)/Q²`. The same bound
holds for its correlation with `z(jy)` when `x < j ≤ M`. -/
structure FactorCancellation (P M : ℕ) (Q : ℝ) (z : ℕ → ℂ) : Prop where
  line : ∀ x ∈ Icc 1 M, ∀ l h : ℕ, P / x ≤ l → h ≤ 2 * P / x →
    ‖∑ y ∈ Ioc l h, z (x * y)‖ ≤ P / (x : ℝ) / Q ^ 2
  pair : ∀ x ∈ Icc 1 M, ∀ j : ℕ, x < j → j ≤ M →
    ∀ l h : ℕ, P / x ≤ l → h ≤ 2 * P / x →
    ‖∑ y ∈ Ioc l h, z (x * y) * conj (z (j * y))‖ ≤ P / (x : ℝ) / Q ^ 2

/-- Any fixed natural power of `log R` is at most `R` for all sufficiently
large natural `R`, by `Real.isLittleO_pow_log_id_atTop`. -/
theorem log_pow_le_eventually (n : ℕ) :
    ∀ᶠ R : ℕ in atTop, log (R : ℝ) ^ n ≤ R := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((Real.isLittleO_pow_log_id_atTop (n := n)).bound (by norm_num : (0 : ℝ) < 1))] with R hr
  simpa [Real.norm_eq_abs] using (le_abs_self _).trans hr

private lemma interval (B d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ R : ℕ in atTop, ∀ (P x l h : ℕ) (m : ℝ), 0 < x →
      (R : ℝ) ^ 30 ≤ P / (x : ℝ) →
      R * ((P : ℝ) / x) ^ d ≤ |m| → |m| ≤ (R : ℝ) ^ B * ((P : ℝ) / x) ^ d →
      P / x ≤ l → h ≤ 2 * P / x →
      ‖∑ y ∈ Ioc l h, (𝐞 (m / (y : ℝ) ^ d) : ℂ)‖ ≤
        P / (x : ℝ) / (log R ^ 10) ^ 2 := by
  obtain ⟨C, hC, hi⟩ := reciprocal_form_bound B d hd
  filter_upwards [hi, log_pow_le_eventually (21 * 2 ^ B),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)]
    with R hR hr hc
  intro P x l h m hx hy hl hu h₁ h₂
  change C ≤ log R at hc
  have hr' : 1 ≤ log R := hC.trans hc
  have hp : 0 < log R := by linarith
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  rw [pow_mul] at hr
  have ha : P / (x : ℝ) ≤ (↑(l + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hx']
    exact_mod_cast le_trans (Nat.lt_mul_div_succ P hx).le (by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ h₁))
  have hb : (↑(h + 1 : ℕ) : ℝ) ≤ 2 * (P / (x : ℝ)) + 1 := by
    push_cast
    rw [← mul_div_assoc, add_le_add_iff_right, le_div_iff₀ hx']
    exact_mod_cast Nat.le_div_iff_mul_le hx |>.mp h₂
  have he := hR _ _ _ _ _ _ (one_le_pow₀ hr') hr hy
    (ReciprocalForm.power (D := d * (P / (x : ℝ))) (by positivity) (abs_nonneg m) d)
    hl hu ha hb
  rw [show Ico (l + 1) (h + 1) = Ioc l h from Ico_succ_succ_eq_Ioc ..] at he
  have hn : ‖∑ y ∈ Ioc l h, (𝐞 (m / (y : ℝ) ^ d) : ℂ)‖ ≤
      C * (P / (x : ℝ)) / log R ^ 21 := by
    rcases le_total 0 m with hm | hm
    · rwa [abs_of_nonneg hm] at he
    · rw [abs_of_nonpos hm] at he
      simpa only [neg_div, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, ← map_sum,
        Complex.norm_conj] using he
  refine hn.trans ?_
  calc
    _ ≤ log R * (P / (x : ℝ)) / log R ^ 21 := by gcongr
    _ = _ := by field_simp

private lemma separation {d i j : ℕ} (hd : 1 ≤ d) (hi : 0 < i) (hij : i < j) :
    1 / (j : ℝ) ≤ 1 - ((i : ℝ) / j) ^ d ∧ 1 - ((i : ℝ) / j) ^ d ≤ 1 := by
  have hj : 0 < (j : ℝ) := by exact_mod_cast hi.trans hij
  have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hle : (i : ℝ) / j ≤ 1 := (div_le_one hj).mpr (by linarith)
  refine ⟨?_, sub_le_self _ (by positivity)⟩
  have hh := pow_le_of_le_one (by positivity : (0 : ℝ) ≤ i / (j : ℝ)) hle (by omega : d ≠ 0)
  have : 1 / (j : ℝ) + (i : ℝ) / j ≤ 1 := by
    rw [← add_div, div_le_one hj]; linarith
  linarith

private lemma scaled {P M R B d x : ℕ} {v t : ℝ}
    (_hx : 0 < x) (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : 1 ≤ M * t)
    (hl : R * (M : ℝ) * (P : ℝ) ^ d ≤ |v|) (hu : |v| ≤ (R : ℝ) ^ B * (P : ℝ) ^ d) :
    R * ((P : ℝ) / x) ^ d ≤ |v / (x : ℝ) ^ d * t| ∧
    |v / (x : ℝ) ^ d * t| ≤ (R : ℝ) ^ B * ((P : ℝ) / x) ^ d := by
  rw [abs_mul, abs_div, abs_of_nonneg ht, abs_of_nonneg (by positivity : 0 ≤ (x : ℝ) ^ d),
    div_pow, ← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div]
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ R * (P : ℝ) ^ d * (M * t) := le_mul_of_one_le_right (by positivity) hm
      _ = R * (M : ℝ) * (P : ℝ) ^ d * t := by ring
      _ ≤ _ := by gcongr
  · exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg v) ht').trans hu) (by positivity)

/-- Specialize `AddChar.map_sub_eq_div` to the two reciprocal powers and factor their difference. -/
private lemma char_pair (d i j y : ℕ) (hi : 0 < i) (v : ℝ) :
    (𝐞 (v / ((i * y : ℕ) : ℝ) ^ d) : ℂ) * conj (𝐞 (v / ((j * y : ℕ) : ℝ) ^ d) : ℂ) =
      𝐞 (v / (i : ℝ) ^ d * (1 - ((i : ℝ) / j) ^ d) / (y : ℝ) ^ d) := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← div_eq_mul_inv,
    ← AddChar.map_sub_eq_div]
  push_cast
  rw [mul_pow, mul_pow, div_pow, ← div_div, ← div_div v, ← sub_div, mul_sub, mul_one,
    div_mul_div_cancel₀ (by positivity : (i : ℝ) ^ d ≠ 0)]

private lemma factors (B d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ R : ℕ in atTop, ∀ (P M : ℕ) (v : ℝ),
      (R : ℝ) ^ 30 * M ≤ P →
      R * (M : ℝ) * (P : ℝ) ^ d ≤ |v| → |v| ≤ (R : ℝ) ^ B * (P : ℝ) ^ d →
      FactorCancellation P M (log R ^ 10) (fun n => 𝐞 (v / (n : ℝ) ^ d)) := by
  filter_upwards [interval B d hd] with R h
  intro P M v hp hl hu
  have hs (i : ℕ) (hi : i ∈ Icc 1 M) :
      (R : ℝ) ^ 30 ≤ P / (i : ℝ) := by
    obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
    apply (le_div_iff₀ (by exact_mod_cast show 0 < i from hi₁ : 0 < (i : ℝ))).mpr
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi₂) (by positivity)).trans hp
  constructor
  · intro i hi l r hl' hr'
    obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
    obtain ⟨ha, hb⟩ := scaled (x := i) hi₁ zero_le_one le_rfl
      (by rw [mul_one]; exact_mod_cast hi₁.trans hi₂) hl hu
    rw [mul_one] at ha hb
    simpa only [Nat.cast_mul, mul_pow, div_div] using h _ _ _ _ _ hi₁ (hs i hi)
      ha hb hl' hr'
  · intro i hi j hij hj l r hl' hr'
    have hi₁ := (mem_Icc.mp hi).1
    obtain ⟨ht, ht'⟩ := separation hd hi₁ hij
    have ht₀ := (by positivity : 0 ≤ 1 / (j : ℝ)).trans ht
    have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < i from hi₁).trans hij
    have hm := ((div_le_iff₀ hj').mp ht).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hj) ht₀)
    rw [mul_comm] at hm
    obtain ⟨ha, hb⟩ := scaled hi₁ ht₀ ht' hm hl hu
    simp_rw [char_pair d i j _ hi₁]
    exact h _ _ _ _ _ hi₁ (hs i hi) ha hb hl' hr'

/-- Fix a nonzero integer frequency `a` and `1 ≤ d ≤ 3`. For every
sufficiently large natural `R`, put `P = R^64`. Uniformly for
`P^4 ≤ v ≤ P^70`, the phase `a v / n^d` gives line and pair cancellation
up to first factor `2 R^32`, with `Q = (log R)^10`. -/
theorem phase_cancellation {a : ℤ} (ha : a ≠ 0) {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 3) :
    ∀ᶠ R : ℕ in atTop, ∀ v : ℕ, (R ^ 64) ^ 4 ≤ v → v ≤ (R ^ 64) ^ 70 →
      FactorCancellation (R ^ 64) (2 * R ^ 32) (log R ^ 10)
        (fun n => 𝐞 (a * (v : ℝ) / (n : ℝ) ^ d)) := by
  filter_upwards [factors (64 * 70 + 1) d hd, eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |(a : ℝ)|)] with R h hr hR
  intro v hv hv'
  have hr₂ : 2 ≤ (R : ℝ) := by exact_mod_cast hr
  have hr₁ : 1 ≤ (R : ℝ) := by linarith
  have hl : ((R : ℝ) ^ 64) ^ 4 ≤ v := by exact_mod_cast hv
  have hu : (v : ℝ) ≤ ((R : ℝ) ^ 64) ^ 70 := by exact_mod_cast hv'
  have ha' : 1 ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  apply h
  · push_cast
    calc
      _ ≤ (R : ℝ) ^ 30 * (R * (R : ℝ) ^ 32) := by gcongr
      _ = (R : ℝ) ^ 63 := by rw [← pow_succ', ← pow_add]
      _ ≤ _ := pow_le_pow_right₀ hr₁ (by decide)
  · push_cast
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v)]
    refine le_trans (le_trans ?_ hl) (le_mul_of_one_le_left (by positivity) ha')
    calc
      _ ≤ (R : ℝ) * (R * (R : ℝ) ^ 32) * ((R : ℝ) ^ 64) ^ 3 := by
        gcongr; exact one_le_pow₀ hr₁
      _ = (R : ℝ) ^ (34 + 64 * 3) := by rw [← pow_succ', ← pow_succ', ← pow_mul, ← pow_add]
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hr₁ (by decide)
  · push_cast
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v)]
    refine le_trans (mul_le_mul hR hu (by positivity) (by positivity)) ?_
    rw [← pow_mul, ← pow_succ']
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ hr₁))

end MathlibExt.NumberTheory.SquarefreeBinomial
