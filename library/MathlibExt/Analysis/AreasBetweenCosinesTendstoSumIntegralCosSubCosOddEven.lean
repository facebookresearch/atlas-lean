/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.SpecialFunctions.Trigonometric.CotangentLimit
import MathlibExt.Analysis.SpecialFunctions.Trigonometric.HalfPeriodSineSumEven

/-!
# Alternating cosine integrals for even multipliers and odd frequencies

For an even natural multiplier `q` and odd frequencies `2 * m + 1`, the alternating
integral sums tend to zero when `q % 4 = 0`, and to `16 / (q ^ 2 * π)` otherwise.
The proof evaluates the integrals, telescopes the endpoint values, and applies the
even-modulus sine-sum formula and the weighted cotangent limit.

Source: Muhammad Adam Dombrowski and Gregory Dresden, *Areas Between Cosines*,
Journal of Integer Sequences 28 (2025), Article 25.2.3, Lemma 10
(`jis-2025-25.2.3-lem-10`).
-/

namespace MetaMathlibExt

@[expose] public section

open Real Filter Topology

private lemma alternating_eq {q m : ℕ} (hq : Even q) :
    (∑ l ∈ Finset.Icc 1 m,
      ((∫ x in (((l : ℝ) - 1) * π / ((2 * m + 1 : ℝ) - 1))..((l : ℝ) * π / ((2 * m + 1 : ℝ) + 1)),
          (cos (q * x) - cos (q * (2 * m + 1 : ℝ) * x))) -
        ∫ x in ((l : ℝ) * π / ((2 * m + 1 : ℝ) + 1))..((l : ℝ) * π / ((2 * m + 1 : ℝ) - 1)),
          (cos (q * x) - cos (q * (2 * m + 1 : ℝ) * x)))) =
      if q % 4 = 0 then 0 else
        (2 / (q : ℝ)) * ((1 / (2 * m + 1 : ℝ) - 1) *
          cot ((q * π / 2) / ((2 * m + 1 : ℝ) - 1)) +
          (1 / (2 * m + 1 : ℝ) + 1) *
          cot ((q * π / 2) / ((2 * m + 1 : ℝ) + 1))) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · split_ifs with h4
    · simp
    · obtain ⟨j, rfl⟩ : ∃ j, q = 4 * j + 2 := ⟨q / 4, by rcases hq with ⟨r, hr⟩; omega⟩
      have hc : cos ((4 * (j : ℝ) + 2) * π / 2 / (1 + 1)) = 0 := by
        rw [Real.cos_eq_zero_iff]
        exact ⟨j, by push_cast; ring⟩
      simp [Real.cot_eq_cos_div_sin, hc]
  let k : ℝ := 2 * m + 1
  let F (x : ℝ) := sin (q * x) / q - sin (q * k * x) / (q * k)
  let A (l : ℕ) := F (l * π / (k + 1))
  let B (l : ℕ) := F (l * π / (k - 1))
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk : k ≠ 0 := by dsimp [k]; positivity
  have hkm : k - 1 = (2 * m : ℝ) := by dsimp [k]; ring
  have hkp : k + 1 = (2 * (m + 1) : ℝ) := by dsimp [k]; ring
  have hn : k - 1 ≠ 0 := by rw [hkm]; positivity
  have hp : k + 1 ≠ 0 := by rw [hkp]; positivity
  have hint (a b : ℝ) :
      (∫ x in a..b, (cos (q * x) - cos (q * k * x))) = F b - F a := by
    have hc (c : ℝ) (hc : c ≠ 0) :
        (∫ x in a..b, cos (c * x)) = (sin (c * b) - sin (c * a)) / c := by
      rw [intervalIntegral.integral_comp_mul_left _ hc, integral_cos, smul_eq_mul]
      ring
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun x : ℝ => cos (q * x))).intervalIntegrable a b)
      ((by fun_prop : Continuous (fun x : ℝ => cos (q * k * x))).intervalIntegrable a b),
      hc q hqR, hc (q * k) (mul_ne_zero hqR hk)]
    dsimp [F]
    ring
  have hperiod (x : ℝ) (l : ℕ) : sin (x + ((q * l : ℕ) : ℝ) * π) = sin x := by
    rw [sin_add_nat_mul_pi, (hq.mul_right l).neg_one_pow, one_mul]
  have hA (l : ℕ) :
      A l = (1 / (q : ℝ)) * (1 / k + 1) * sin (q * l * π / (k + 1)) := by
    have hphase : (q : ℝ) * k * (l * π / (k + 1)) =
        -(q * l * π / (k + 1)) + ((q * l : ℕ) : ℝ) * π := by
      push_cast
      field_simp
      ring
    dsimp [A, F]
    rw [hphase, hperiod, sin_neg]
    rw [show (q : ℝ) * (l * π / (k + 1)) = q * l * π / (k + 1) by ring]
    field_simp
    ring
  have hB (l : ℕ) :
      B l = (1 / (q : ℝ)) * (1 - 1 / k) * sin (q * l * π / (k - 1)) := by
    have hphase : (q : ℝ) * k * (l * π / (k - 1)) =
        q * l * π / (k - 1) + ((q * l : ℕ) : ℝ) * π := by
      push_cast
      field_simp
      ring
    dsimp [B, F]
    rw [hphase, hperiod]
    rw [show (q : ℝ) * (l * π / (k - 1)) = q * l * π / (k - 1) by ring]
    field_simp
  have hhalf : sin ((q : ℝ) * π / 2) = 0 := by
    obtain ⟨r, rfl⟩ := hq
    rw [Nat.cast_add, show ((r : ℝ) + r) * π / 2 = r * π by ring, sin_nat_mul_pi]
  have hlast (n : ℕ) (hn : 0 < n) :
      sin ((q : ℝ) * n * π / (2 * n)) = 0 := by
    rw [show (q : ℝ) * n * π / (2 * n) = q * π / 2 by
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp]
    exact hhalf
  have hBm : B m = 0 := by rw [hB, hkm, hlast m (by omega), mul_zero]
  have hB0 : B 0 = 0 := by simp [B, F]
  have hsum (n : ℕ) (hn : 0 < n) :
      (∑ l ∈ Finset.Icc 1 n, sin (q * l * π / (2 * n : ℝ))) =
        if q % 4 = 0 then 0 else cot ((q * π / 2) / (2 * n : ℝ)) := by
    have h := sum_sin_pi_mul_div_of_even_of_even (N := 2 * n) (by omega) (even_two_mul n) hq
    simpa only [show (2 * n) / 2 = n by omega, Nat.cast_mul, Nat.cast_ofNat,
      show (q : ℝ) * π / (2 * (2 * n)) = (q * π / 2) / (2 * n) by ring] using h
  have hplus : (∑ l ∈ Finset.Icc 1 m, sin (q * l * π / (k + 1))) =
      if q % 4 = 0 then 0 else cot ((q * π / 2) / (k + 1)) := by
    rw [hkp]
    calc
      _ = ∑ l ∈ Finset.Icc 1 (m + 1), sin (q * l * π / (2 * (m + 1) : ℝ)) := by
        rw [Finset.sum_Icc_succ_top (by omega)]
        simp only [Nat.cast_add, Nat.cast_one]
        have hz : sin ((q : ℝ) * (m + 1) * π / (2 * (m + 1))) = 0 := by
          simpa only [Nat.cast_add, Nat.cast_one] using hlast (m + 1) (by omega)
        rw [hz, add_zero]
      _ = _ := by simpa only [Nat.cast_add, Nat.cast_one] using hsum (m + 1) (by omega)
  have hminus : (∑ l ∈ Finset.Icc 1 m, sin (q * l * π / (k - 1))) =
      if q % 4 = 0 then 0 else cot ((q * π / 2) / (k - 1)) := by
    rw [hkm]
    exact hsum m (by omega)
  have htel : (∑ l ∈ Finset.Icc 1 m, (B l - B (l - 1))) = 0 := by
    have h := Finset.sum_Icc_sub hm (fun l => B (l - 1))
    simpa only [Nat.add_sub_cancel, Nat.sub_self, hBm, hB0, sub_self] using h
  have hterm (l : ℕ) (hl : l ∈ Finset.Icc 1 m) :
      ((∫ x in (((l : ℝ) - 1) * π / (k - 1))..((l : ℝ) * π / (k + 1)),
          (cos (q * x) - cos (q * k * x))) -
        ∫ x in ((l : ℝ) * π / (k + 1))..((l : ℝ) * π / (k - 1)),
          (cos (q * x) - cos (q * k * x))) =
        2 * (A l - B l) + (B l - B (l - 1)) := by
    rw [hint, hint]
    have hl1 := (Finset.mem_Icc.mp hl).1
    dsimp [A, B]
    rw [Nat.cast_sub hl1, Nat.cast_one]
    ring
  change (∑ l ∈ Finset.Icc 1 m, _) = _
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, htel, add_zero,
    ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun l _ => hA l), Finset.sum_congr rfl (fun l _ => hB l),
    ← Finset.mul_sum, ← Finset.mul_sum, hplus, hminus]
  split_ifs <;> ring

/-- **Alternating integral sums of $\cos qx - \cos qkx$ for even $q$ and odd $k$.** Let $q$ be an
even natural number, for each natural number $m$ put $k = 2m + 1$, and let
$f(x) = \cos(qx) - \cos(qkx)$. Then, as $m \to \infty$,
$$\sum_{\ell=1}^{m} \left(\int_{(\ell-1)\pi/(k-1)}^{\ell\pi/(k+1)} f(x)\,dx -
\int_{\ell\pi/(k+1)}^{\ell\pi/(k-1)} f(x)\,dx\right)$$
tends to $0$ if $q \equiv 0 \pmod 4$ and to $16/(q^2\pi)$ if $q \equiv 2 \pmod 4$.

Source: Muhammad Adam Dombrowski and Gregory Dresden, *Areas Between Cosines*,
Journal of Integer Sequences 28 (2025), Article 25.2.3, Lemma 10
(`jis-2025-25.2.3-lem-10`). -/
public theorem tendsto_sum_integral_cos_sub_cos_odd_even {q : ℕ} (hq : Even q) :
    Tendsto (fun m : ℕ => ∑ l ∈ Finset.Icc 1 m,
      ((∫ x in (((l : ℝ) - 1) * π / ((2 * m + 1 : ℝ) - 1))..((l : ℝ) * π / ((2 * m + 1 : ℝ) + 1)),
          (cos (q * x) - cos (q * (2 * m + 1 : ℝ) * x))) -
        ∫ x in ((l : ℝ) * π / ((2 * m + 1 : ℝ) + 1))..((l : ℝ) * π / ((2 * m + 1 : ℝ) - 1)),
          (cos (q * x) - cos (q * (2 * m + 1 : ℝ) * x)))) atTop
      (𝓝 (if q % 4 = 0 then 0 else 16 / ((q : ℝ) ^ 2 * π))) := by
  by_cases hmod : q % 4 = 0
  · rw [ite_eq_left hmod]
    refine tendsto_const_nhds.congr fun m => ?_
    rw [alternating_eq hq, ite_eq_left hmod]
  · rw [ite_eq_right hmod]
    have hq0 : q ≠ 0 := by rintro rfl; exact hmod rfl
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
    have hx : (q : ℝ) * π / 2 ≠ 0 := by positivity
    have hodd : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
      tendsto_atTop_mono (fun m => by change m ≤ 2 * m + 1; omega) tendsto_id
    have h := ((tendsto_cot_div_pred_add_cot_div_succ hx).comp hodd).const_mul (2 / (q : ℝ))
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
    rw [show (2 / (q : ℝ)) * (4 / (q * π / 2)) = 16 / ((q : ℝ) ^ 2 * π) by
      field_simp; ring] at h
    refine h.congr fun m => ?_
    rw [alternating_eq hq, ite_eq_right hmod]

end

end MetaMathlibExt
