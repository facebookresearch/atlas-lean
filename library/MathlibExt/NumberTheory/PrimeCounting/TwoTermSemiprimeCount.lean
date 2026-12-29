/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.PrimeLogMoments
public import MathlibExt.NumberTheory.PrimeCounting.SemiprimeHyperbola
import MathlibExt.NumberTheory.PrimeCounting.TwoTermPrimeCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Cast

/-!
# Two terms of the semiprime counting function

Apply the prime count estimate uniformly above the square root of the cutoff. Partial fractions
separate the resulting sum into the reciprocal sum and a smooth logarithmic weight. The latter
retains the constant term of the first logarithmic prime sum.
-/

open Filter Real Set

namespace MetaMathlibExt
namespace Semiprime

private noncomputable abbrev P (t : ℝ) : ℝ := Nat.primeCounting ⌊exp t⌋₊
private noncomputable abbrev B := meisselMertensConstant
private noncomputable abbrev b := -eulerMascheroniConstant -
  ∑' p : Nat.Primes, log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))
private noncomputable abbrev S (T : ℝ) := Nat.primesLE ⌊exp (T / 2)⌋₊
private noncomputable abbrev recip (T : ℝ) := ∑ p ∈ S T, (1 : ℝ) / p
private noncomputable def weight (T v : ℝ) := (1 + 1 / T) / (T - v) + 1 / (T - v) ^ 2
private noncomputable def slope (T v : ℝ) := (1 + 1 / T) / (T - v) ^ 2 + 2 / (T - v) ^ 3
private noncomputable def primitive (T v : ℝ) := -(1 + 1 / T) * log (T - v) + 1 / (T - v)

private lemma deriv_weight {T v : ℝ} (hv : 0 < T - v) :
    HasDerivAt (weight T) (slope T v) v := by
  have h := (hasDerivAt_const v T).sub (hasDerivAt_id' v)
  convert ((hasDerivAt_const v (1 + 1 / T)).fun_div h hv.ne').add
    ((hasDerivAt_const v 1).fun_div (h.fun_pow 2) (pow_ne_zero _ hv.ne')) using 1
  · rfl
  unfold slope; simp only [Pi.sub_apply]; push_cast; field_simp; ring

private lemma deriv_primitive {T v : ℝ} (hv : 0 < T - v) :
    HasDerivAt (primitive T) (weight T v) v := by
  have h := (hasDerivAt_const v T).sub (hasDerivAt_id' v)
  convert ((h.log hv.ne').const_mul (-(1 + 1 / T))).add
    ((hasDerivAt_const v 1).fun_div h hv.ne') using 1
  · rfl
  unfold weight; simp only [Pi.sub_apply]; ring

private lemma weight_estimate : ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop,
    |(∑ p ∈ S T, log p / p * weight T (log p)) -
      ((1 + 1 / T) * log 2 + 1 / T + b * (1 / T + 2 / T ^ 2))| ≤ D / T ^ 2 := by
  obtain ⟨C, hc, h⟩ := PrimeCounting.weighted_estimate
  refine ⟨56 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, (tendsto_id.atTop_div_const (by norm_num :
    (0 : ℝ) < 2)).eventually h] with T ht hT
  have hp : 0 < T := by linarith
  have h1 : 1 + 1 / T ≤ 2 := by
    linarith [show 1 / T ≤ 1 from (div_le_iff₀ hp).mpr (by linarith)]
  have hv (t : ℝ) (ht' : t ∈ Icc 0 (T / 2)) : 0 < T - t := by linarith [ht'.2]
  have hK (t : ℝ) (ht' : t ∈ Icc 0 (T / 2)) : |slope T t| ≤ 24 / T ^ 2 := by
    have h2 : T / 2 ≤ T - t := by linarith [ht'.2]
    have ht0 := hv t ht'
    unfold slope
    rw [abs_of_pos (by positivity)]
    calc
      _ ≤ 2 / (T / 2) ^ 2 + 2 / (T / 2) ^ 3 := by gcongr
      _ ≤ _ := by field_simp; linarith
  have hw : |weight T (T / 2)| ≤ 8 := by
    unfold weight
    rw [show T - T / 2 = T / 2 by ring, abs_of_pos (by positivity)]
    calc
      _ ≤ 2 / (T / 2) + 1 / (T / 2) ^ 2 := by gcongr
      _ ≤ _ := by field_simp; nlinarith
  have h₀ : weight T 0 = 1 / T + 2 / T ^ 2 := by unfold weight; rw [sub_zero]; ring
  have hG : primitive T (T / 2) - primitive T 0 = (1 + 1 / T) * log 2 + 1 / T := by
    unfold primitive
    rw [show T - T / 2 = T / 2 by ring, sub_zero, log_div hp.ne' (by norm_num)]; ring
  have H := hT (weight T) (slope T) (primitive T) (24 / T ^ 2) (by positivity)
    (fun t ht' => deriv_weight (hv _ ht'))
    (by unfold slope; fun_prop (disch := intros t ht'; exact pow_ne_zero _ (hv t ht').ne'))
    (fun t ht' => deriv_primitive (hv _ ht')) hK
  simp only [id, h₀, hG] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div_of_nonneg_right hw
    (sq_nonneg _)) _) hc.le).trans_eq (by ring))

private lemma recip_estimate : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    |recip T - (log T - log 2 + B)| ≤ C / T ^ 2 ∧ recip T ≤ 2 * log T := by
  obtain ⟨C, hc, h⟩ := PrimeCounting.reciprocal_estimate
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, (tendsto_id.atTop_div_const (by norm_num :
    (0 : ℝ) < 2)).eventually h, tendsto_log_atTop.eventually_ge_atTop (C + B)] with T ht hT hl
  change |recip T - log (T / 2) - B| ≤ C / (T / 2) ^ 2 at hT
  rw [log_div (by linarith) (by norm_num), ← sub_add_eq_sub_sub] at hT
  have he : C / (T / 2) ^ 2 ≤ C := div_le_self hc.le (one_le_pow₀ (by linarith))
  constructor
  · exact hT.trans_eq (by ring)
  · linarith [abs_le.mp hT, log_pos (by norm_num : (1 : ℝ) < 2)]

private noncomputable def main (T : ℝ) :=
  ∑ p ∈ S T, (1 : ℝ) / p * (1 / (T - log p) + 1 / (T - log p) ^ 2)

private lemma split_main {T : ℝ} (ht : 0 < T) : T * main T =
    (1 + 1 / T) * recip T + ∑ p ∈ S T, log p / p * weight T (log p) := by
  unfold main recip
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hl := (log_le_iff_le_exp hp').mpr ((Nat.le_floor_iff (exp_pos _).le).mp hle)
  have hn : 0 < T - log p := by linarith
  unfold weight
  field_simp; ring

private lemma main_estimate : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    |T * main T - (log T + B + (log T + B + 1 + b) / T)| ≤ C / T ^ 2 := by
  obtain ⟨C, hc, hr⟩ := recip_estimate
  obtain ⟨D, hd, hw⟩ := weight_estimate
  refine ⟨2 * C + D + 2 * |b|, by positivity, ?_⟩
  filter_upwards [hr, hw, eventually_ge_atTop 2] with T hR hW ht
  have hp : 0 < T := by linarith
  let A := 1 + 1 / T
  have ha : |A| ≤ 2 := by
    unfold A; rw [abs_of_pos (by positivity)]
    linarith [show 1 / T ≤ 1 from (div_le_iff₀ hp).mpr (by linarith)]
  have h₁ : |A * (recip T - (log T - log 2 + B))| ≤ 2 * (C / T ^ 2) := by
    rw [abs_mul]; exact mul_le_mul ha hR.1 (abs_nonneg _) (by norm_num)
  have h₂ : |2 * b / T ^ 2| = 2 * |b| / T ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : 0 < T ^ 2)]
  rw [split_main hp]
  have h₃ := abs_le.mp h₂.le
  unfold A at h₁
  simp only [div_eq_mul_inv] at h₁ hW h₃ ⊢
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h₁, abs_le.mp hW]

private lemma sum_estimate : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    |(∑ p ∈ S T, P (T - log p)) - exp T * main T| ≤ C * (exp T * log T / T ^ 3) := by
  obtain ⟨C, hc, h⟩ := primeCounting_two_terms
  obtain ⟨N, hn⟩ := eventually_atTop.1 h
  obtain ⟨_, _, hR⟩ := recip_estimate
  refine ⟨16 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * N), eventually_ge_atTop 2, hR] with T ht ht' hT
  have hp : 0 < T := by linarith
  unfold main
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ S T, 8 * C * (exp T / T ^ 3) * (1 / (p : ℝ)) := by
      refine Finset.sum_le_sum fun p hpr => ?_
      obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hpr
      have h₀ : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hl := (log_le_iff_le_exp h₀).mpr ((Nat.le_floor_iff (exp_pos _).le).mp hle)
      have hx : T / 2 ≤ T - log p := by linarith
      have hz := hn (T - log p) (by linarith)
      rw [exp_sub T (log p), exp_log h₀] at hz
      rw [P, exp_sub T (log p), exp_log h₀, ← mul_assoc (exp T), mul_one_div]
      exact hz.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
        (pow_pos (by positivity : 0 < T / 2) 3) (pow_le_pow_left₀ (by positivity) hx 3))
        hc.le).trans_eq (by ring))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hT.2 (by positivity)).trans_eq (by ring)

private lemma square_estimate : ∀ᶠ T : ℝ in atTop,
    |P (T / 2) * (P (T / 2) - 1) / 2 - exp T * (2 / T ^ 2)| ≤
      24 * (exp T / T ^ 3) := by
  obtain ⟨C, hc, h⟩ := primeCounting_two_terms
  have hl : Tendsto (fun T : ℝ => T / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [hl.eventually h, hl.eventually_ge_atTop C, eventually_ge_atTop 8,
    hl.eventually ((tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 4)] with T hT hC ht hE
  let E := exp (T / 2)
  let y := P (T / 2)
  have hp : 0 < T := by linarith
  have he : 0 < E := exp_pos _
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have h₀ : E * E = exp T := by unfold E; rw [← exp_add, add_halves]
  have hx : T ^ 2 ≤ E := by
    rw [le_div_iff₀ (by positivity : 0 < (T / 2) ^ 2)] at hE
    unfold E; linarith
  have h₁ : |y - E * (1 / (T / 2) + 1 / (T / 2) ^ 2)| ≤ 4 * E / T ^ 2 := by
    refine hT.trans ?_
    change C * (E / (T / 2) ^ 3) ≤ _
    calc
      _ ≤ T / 2 * (E / (T / 2) ^ 3) := by gcongr
      _ = _ := by field_simp; norm_num
  have hy' : |y - 2 * E / T| ≤ 8 * E / T ^ 2 := by
    rw [show E * (1 / (T / 2) + 1 / (T / 2) ^ 2) = 2 * E / T + 4 * E / T ^ 2 by ring] at h₁
    have h0 : 0 ≤ 4 * E / T ^ 2 := by positivity
    rw [abs_le, show 8 * E / T ^ 2 = 2 * (4 * E / T ^ 2) by ring]
    constructor <;> linarith [abs_le.mp h₁]
  have hyu : y ≤ 3 * E / T := by
    have hsmall : 8 * E / T ^ 2 ≤ E / T := by field_simp; exact ht
    linarith [(abs_le.mp hy').2, show 3 * E / T = 2 * E / T + E / T by ring]
  have h₂ : |y + 2 * E / T| ≤ 5 * E / T := by
    rw [abs_of_nonneg (by positivity), show 5 * E / T = 3 * E / T + 2 * E / T by ring]
    gcongr
  have hm : |(y - 2 * E / T) * (y + 2 * E / T)| ≤ 40 * (exp T / T ^ 3) := by
    rw [abs_mul, ← h₀]
    exact (mul_le_mul hy' h₂ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hlin : y ≤ 3 * (exp T / T ^ 3) := by
    apply hyu.trans
    rw [← h₀]; field_simp; exact hx
  have heq : y * (y - 1) / 2 - exp T * (2 / T ^ 2) =
      ((y - 2 * E / T) * (y + 2 * E / T) - y) / 2 := by rw [← h₀]; ring
  change |y * (y - 1) / 2 - exp T * (2 / T ^ 2)| ≤ _
  rw [heq, abs_le]
  constructor <;> linarith [abs_le.mp hm]

private lemma combine : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    |(almostPrimeCounting 2 ⌊exp T⌋₊ : ℝ) - exp T / T *
      (log T + B + (log T + (B - 1 + b)) / T)| ≤ C * (exp T * log T / T ^ 3) := by
  obtain ⟨C, hc, h⟩ := sum_estimate
  obtain ⟨D, hd, h'⟩ := main_estimate
  refine ⟨C + D + 24, by positivity, ?_⟩
  filter_upwards [h, h', square_estimate, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 2] with T hs hm hq hl ht
  have hp : 0 < T := by linarith
  have he := congrArg (Nat.cast : ℕ → ℝ) (semiprime_hyperbola T)
  rw [Nat.cast_add, Nat.cast_choose_two, Nat.cast_sum] at he
  change (almostPrimeCounting 2 ⌊exp T⌋₊ : ℝ) + P (T / 2) * (P (T / 2) - 1) / 2 =
    ∑ p ∈ S T, P (T - log p) at he
  rw [← he] at hs
  have hh : |exp T * main T - exp T / T * (log T + B + (log T + B + 1 + b) / T)| ≤
      D * (exp T / T ^ 3) := by
    rw [show exp T * main T = exp T / T * (T * main T) by field_simp, ← mul_sub,
      abs_mul, abs_of_pos (by positivity : 0 < exp T / T)]
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)
  have hle : (D + 24) * (exp T / T ^ 3) ≤ (D + 24) * (exp T * log T / T ^ 3) := by
    gcongr; exact le_mul_of_one_le_right (exp_pos _).le hl
  have id : exp T / T * (log T + B + (log T + (B - 1 + b)) / T) =
      exp T / T * (log T + B + (log T + B + 1 + b) / T) - exp T * (2 / T ^ 2) := by ring
  rw [id, abs_le]
  constructor <;> linarith only [abs_le.mp hs, abs_le.mp hh, abs_le.mp hq, hle]

end Semiprime

/-- Let `β` be the Meissel–Mertens constant, `γ` the Euler–Mascheroni constant, and
`c = β − 1 − γ − ∑ₚ log p / (p (p−1))`, with the sum over all primes. There exists a real
constant `C > 0` such that for all sufficiently large real `T`, the number of semiprimes
at most `exp T`, including prime squares, differs from
`(exp T / T) * (log T + β + (log T + c) / T)` by at most `C * exp T * log T / T³`. -/
public theorem semiprime_count_two_terms : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    |(almostPrimeCounting 2 ⌊exp T⌋₊ : ℝ) - exp T / T *
      (log T + meisselMertensConstant + (log T + (meisselMertensConstant - 1 -
        eulerMascheroniConstant - ∑' p : Nat.Primes,
          log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))) / T)| ≤
      C * (exp T * log T / T ^ 3) := by
  simpa only [Semiprime.B, Semiprime.b, sub_eq_add_neg, add_assoc] using Semiprime.combine

end MetaMathlibExt
