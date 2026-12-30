/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.Burgess.ShiftEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.BalLogarithmicIntegralSum
import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.LinearCombination

/-!
# Burgess's estimate for short character sums

For intervals of length at most `q^(5/8)`, average shifts by products of a
small prime and a number below `q^(1/4)`. Bound the two end intervals by
induction on the length. The harmonic moments of the divisor function
absorb both the fourth moment loss and the primes excluded by the level.
-/

open Filter Finset

/-- For every positive `δ`, all sufficiently large natural numbers `q` satisfy
`1 + log q ≤ q^δ`. -/
public theorem Real.eventually_one_add_log_natCast_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, 1 + Real.log q ≤ (q : ℝ) ^ δ := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [((tendsto_rpow_div_log_atTop hδ).comp ht).eventually_ge_atTop 2,
    (tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with q hq hl
  change 1 ≤ log (q : ℝ) at hl
  have h := (le_div_iff₀ (by linarith : 0 < log (q : ℝ))).mp hq
  linarith

namespace DirichletCharacter

private lemma divisor_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, (q.divisors.card : ℝ) ≤ (q : ℝ) ^ δ := by
  obtain ⟨r, hr⟩ := exists_nat_gt (2 / δ)
  have hr' : (0 : ℝ) < r := (by positivity : (0 : ℝ) < 2 / δ).trans hr
  have hr0 : 0 < r := by exact_mod_cast hr'
  filter_upwards [eventually_ge_atTop 1,
    Real.eventually_one_add_log_natCast_le_rpow (δ := 1 / ((2 ^ r : ℕ) : ℝ)) (by positivity)]
    with q hq hl
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by positivity
  have hm := MetaMathlibExt.DirichletPolynomial.sum_divisor_pow_div_le r q
  have hlog := Real.log_natCast_nonneg q
  apply le_of_pow_le_pow_left₀ hr0.ne' (by positivity)
  calc
    _ ≤ (1 + Real.log q) ^ (2 ^ r : ℕ) * (q : ℝ) := by
      apply (div_le_iff₀ hq0).mp
      refine le_trans ?_ hm
      exact single_le_sum (f := fun n : ℕ => (n.divisors.card : ℝ) ^ r / n)
        (fun _ _ => by positivity) (mem_Icc.mpr ⟨hq, le_rfl⟩)
    _ ≤ ((q : ℝ) ^ (1 / ((2 ^ r : ℕ) : ℝ))) ^ (2 ^ r : ℕ) * q := by gcongr
    _ = (q : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_mul_natCast hq0.le, div_mul_cancel₀ _ (by positivity), Real.rpow_one]
      norm_num [sq]
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hq0.le]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith [(div_lt_iff₀ hδ).mp hr])


private lemma loss_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop,
      460 * 1024 * Real.log q * (q.divisors.card : ℝ) ^ 6 ≤ (q : ℝ) ^ δ := by
  have h : 0 < δ / 8 := by positivity
  have ht : Tendsto (fun q : ℕ => (q : ℝ) ^ (δ / 8)) atTop atTop :=
    (tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (460 * 1024),
    Real.eventually_one_add_log_natCast_le_rpow h, divisor_small h,
    eventually_ge_atTop 1] with q hc hl hd hq
  have hl' : Real.log q ≤ (q : ℝ) ^ (δ / 8) := by linarith
  have hlog := Real.log_natCast_nonneg q
  calc
    _ ≤ (q : ℝ) ^ (δ / 8) * (q : ℝ) ^ (δ / 8) * ((q : ℝ) ^ (δ / 8)) ^ 6 := by gcongr
    _ = ((q : ℝ) ^ (δ / 8)) ^ 8 := by ring
    _ = (q : ℝ) ^ δ := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num

private lemma prime_count {q A : ℕ} (hA : 7 ≤ A) (ha : A ≤ q)
    (hsmall : 4 * Real.log q * q.divisors.card ≤ A) :
    (A : ℝ) ≤ 4 * ((A.primesLE.filter fun a => a.Coprime q).card : ℝ) * Real.log q := by
  have hq : q ≠ 0 := by omega
  have he : {a ∈ A.primesLE | ¬ a.Coprime q} ⊆ q.divisors := by
    intro a h
    obtain ⟨ha, hn⟩ := mem_filter.mp h
    rw [(Nat.mem_primesLE.mp ha).2.coprime_iff_not_dvd, not_not] at hn
    exact Nat.mem_divisors.mpr ⟨hn, hq⟩
  have hc : A.primeCounting ≤ (A.primesLE.filter fun a => a.Coprime q).card +
      q.divisors.card := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact (card_filter_add_card_filter_not (s := A.primesLE) (fun a => a.Coprime q)).symm.le.trans
      (Nat.add_le_add_left (card_le_card he) _)
  have hl := Real.log_natCast_nonneg A
  have h : A * Real.log 2 ≤
      (((A.primesLE.filter fun a => a.Coprime q).card : ℝ) + q.divisors.card) * Real.log q := by
    refine (Chebyshev.psi_ge_of_seven_le hA).trans
      ((Chebyshev.psi_le_primeCounting_mul_log A).trans ?_)
    gcongr
    · exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_left
    (show (1 : ℝ) / 2 ≤ Real.log 2 by
      convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
      norm_num)
    (Nat.cast_nonneg (α := ℝ) A)]


private lemma shift_parameters {q H : ℕ} {t : ℝ} (ht : 32 ≤ t) (he : t ^ 16 = q)
    (hlo : t ^ 6 < H) (hhi : (H : ℝ) ≤ t ^ 10)
    (hd : 512 * Real.log q * q.divisors.card ≤ t ^ 2) :
    ∃ (B : ℕ) (P : Finset ℕ), B ^ 4 ≤ q ∧ t ^ 4 ≤ 2 * B ∧
      (H : ℝ) ≤ 512 * P.card * B * Real.log q ∧
      (∀ a ∈ P, a.Prime ∧ a.Coprime q ∧ a ≤ H ∧ 2 * a * H < q) ∧
      ∀ a ∈ P, ∀ j < B, 64 * (a * j) ≤ H := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  let B := ⌊t ^ 4⌋₊
  have hb : (B : ℝ) ≤ t ^ 4 := Nat.floor_le (by positivity)
  have hb1 : 1 ≤ B := Nat.le_floor (by simpa using one_le_pow₀ (n := 4) ht1)
  have hb' : t ^ 4 ≤ 2 * (B : ℝ) := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hb1
    linarith [show t ^ 4 < (B : ℝ) + 1 from Nat.lt_floor_add_one _]
  have hb4 : B ^ 4 ≤ q := by
    have h : (B : ℝ) ^ 4 ≤ q := by
      calc
        _ ≤ (t ^ 4) ^ 4 := by gcongr
        _ = _ := by rw [← pow_mul]; exact he
    exact_mod_cast h
  have ht2 : 1024 ≤ t ^ 2 := by nlinarith
  have hlarge : (1024 : ℝ) * B ≤ H := calc
    _ ≤ t ^ 2 * t ^ 4 := by gcongr
    _ = t ^ 6 := by ring
    _ ≤ _ := hlo.le
  let A := H / (64 * B)
  have ha : 7 ≤ A := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 64 * B)).mpr
    have : 1024 * B ≤ H := by exact_mod_cast hlarge
    omega
  have hu : 64 * (A * B) ≤ H := by
    rw [mul_left_comm]
    exact Nat.div_mul_le_self _ _
  have hu' : 64 * ((A : ℝ) * B) ≤ H := by exact_mod_cast hu
  have hlow : (H : ℝ) ≤ 128 * A * B := by
    have hv := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 64 * B)).mp (Nat.lt_succ_self A)
    have hw : (A + 1) * (64 * B) ≤ 128 * A * B := by
      rw [show 128 * A * B = (2 * A) * (64 * B) by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast hv.le.trans hw
  have hA : t ^ 2 ≤ 128 * (A : ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < t ^ 4)
    calc
      _ = t ^ 6 := by ring
      _ ≤ _ := hlo.le.trans (hlow.trans (by gcongr))
  have hAH : A ≤ H := (Nat.le_mul_of_pos_right A hb1).trans (by omega)
  have hHq : H ≤ q := by
    exact_mod_cast hhi.trans ((pow_le_pow_right₀ ht1 (show 10 ≤ 16 by decide)).trans he.le)
  have hAHq : 2 * A * H < q := by
    suffices (2 : ℝ) * A * H < q by exact_mod_cast this
    apply lt_of_mul_lt_mul_right _ (by positivity : (0 : ℝ) ≤ 32 * B)
    calc
      _ = 64 * ((A : ℝ) * B) * H := by ring
      _ ≤ t ^ 10 * t ^ 10 := by gcongr; exact hu'.trans hhi
      _ = (q : ℝ) * t ^ 4 := by rw [← he]; ring
      _ < _ := by
        have : (0 : ℝ) < q := he ▸ pow_pos ht0 16
        gcongr
        linarith [show (1 : ℝ) ≤ B by exact_mod_cast hb1]
  refine ⟨B, A.primesLE.filter (fun a => a.Coprime q), hb4, hb', ?_, ?_, ?_⟩
  · have hp := prime_count ha (hAH.trans hHq) (by linarith)
    exact hlow.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 128)) (Nat.cast_nonneg B)).trans
      (le_of_eq (by ring)))
  · intro a h
    obtain ⟨ha, hc⟩ := mem_filter.mp h
    obtain ⟨hl, hp⟩ := Nat.mem_primesLE.mp ha
    exact ⟨hp, hc, hl.trans hAH, lt_of_le_of_lt (by gcongr) hAHq⟩
  · intro a h j hj
    have := (Nat.mem_primesLE.mp (mem_filter.mp h).1).1
    exact le_trans (by gcongr) hu


private lemma shifted_fourth {q H B : ℕ} {P : Finset ℕ} {t u : ℝ}
    (ht : 0 < t) (he : t ^ 16 = q) (hb : t ^ 4 ≤ 2 * B)
    (hp : (H : ℝ) ≤ 512 * P.card * B * Real.log q)
    (hd : 460 * 1024 * Real.log q * (q.divisors.card : ℝ) ^ 6 ≤ u ^ 4) :
    460 * (P.card : ℝ) ^ 3 * H ^ 3 * q * B ^ 2 * (q.divisors.card : ℝ) ^ 6 ≤
      ((P.card : ℝ) * B * (t ^ 3 * u * Real.sqrt H)) ^ 4 := by
  have hl := Real.log_natCast_nonneg q
  have hq : (q : ℝ) ≤ t ^ 12 * (2 * B) := by
    rw [← he, show t ^ 16 = t ^ 12 * t ^ 4 by ring]
    gcongr
  have h : 460 * (H : ℝ) * q * (q.divisors.card : ℝ) ^ 6 ≤
      (P.card : ℝ) * B ^ 2 * t ^ 12 * u ^ 4 := by
    calc
      _ ≤ 460 * (512 * P.card * B * Real.log q) * (t ^ 12 * (2 * B)) *
          (q.divisors.card : ℝ) ^ 6 := by gcongr
      _ = (P.card : ℝ) * B ^ 2 * t ^ 12 *
          (460 * 1024 * Real.log q * (q.divisors.card : ℝ) ^ 6) := by ring
      _ ≤ _ := by gcongr
  rw [mul_pow, mul_pow (t ^ 3 * u), show Real.sqrt H ^ 4 = (H : ℝ) ^ 2 by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]]
  linear_combination (P.card : ℝ) ^ 3 * (H : ℝ) ^ 2 * (B : ℝ) ^ 2 * h

variable {q : ℕ} {χ : DirichletCharacter ℂ q}

private lemma end_intervals {H e : ℕ} {T : ℝ} (hT : 0 ≤ T) (he : 64 * e ≤ H)
    (h : ∀ y : ZMod q, ‖∑ i ∈ range e, χ (y + i)‖ ≤ 2 * T * Real.sqrt e)
    (x : ZMod q) :
    ‖(∑ i ∈ range H, χ (x + i)) - ∑ i ∈ range H, χ (x + e + i)‖ ≤ T * Real.sqrt H := by
  have hs (a b : ℕ) : ∑ i ∈ range (a + b), χ (x + i) =
      (∑ i ∈ range a, χ (x + i)) + ∑ i ∈ range b, χ (x + a + i) := by
    simp only [sum_range_add, Nat.cast_add, add_assoc]
  have heq : (∑ i ∈ range H, χ (x + i)) - ∑ i ∈ range H, χ (x + e + i) =
      (∑ i ∈ range e, χ (x + i)) - ∑ i ∈ range e, χ (x + H + i) := by
    linear_combination -hs H e + hs e H - congrArg
      (fun n => ∑ i ∈ range n, χ (x + i)) (add_comm e H)
  have hsmall : 4 * Real.sqrt e ≤ Real.sqrt H := by
    rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast (show 16 * e ≤ H by omega)
  rw [heq]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (h x) (h (x + H))).trans
  linarith [mul_le_mul_of_nonneg_left hsmall hT]


variable [NeZero q]

private lemma short_interval (hχ : χ.IsPrimitive) {t u : ℝ}
    (ht : 32 ≤ t) (he : t ^ 16 = q) (hu : 1 ≤ u)
    (hd : 512 * Real.log q * q.divisors.card ≤ t ^ 2)
    (hl : 460 * 1024 * Real.log q * (q.divisors.card : ℝ) ^ 6 ≤ u ^ 4)
    {H : ℕ} (hhi : (H : ℝ) ≤ t ^ 10) (x : ZMod q) :
    ‖∑ i ∈ range H, χ (x + i)‖ ≤ 2 * (t ^ 3 * u) * Real.sqrt H := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  induction H using Nat.strong_induction_on generalizing x with
  | ind H ih =>
    rcases le_or_gt (H : ℝ) (t ^ 6) with hlo | hlo
    · have hs : Real.sqrt H ≤ t ^ 3 := Real.sqrt_le_iff.mpr
        ⟨by positivity, by rwa [← pow_mul]⟩
      calc
        _ ≤ ∑ _i ∈ range H, (1 : ℝ) :=
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ => χ.norm_le_one _)
        _ = Real.sqrt H * Real.sqrt H := by simp [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        _ ≤ _ := by
          gcongr
          exact hs.trans ((le_mul_of_one_le_right (by positivity) hu).trans
            (le_mul_of_one_le_left (by positivity) (by norm_num)))
    obtain ⟨B, P, hb4, hb, hp, hpr, hshift⟩ := shift_parameters ht he hlo hhi hd
    have hH : 0 < (H : ℝ) := (by positivity : 0 < t ^ 6).trans hlo
    have hpos : 0 < (P.card : ℝ) * B := by
      by_contra! hn
      have := mul_nonpos_of_nonpos_of_nonneg hn (Real.log_natCast_nonneg q)
      linarith
    have hHq : H ≤ q := by
      exact_mod_cast hhi.trans ((pow_le_pow_right₀ ht1 (show 10 ≤ 16 by decide)).trans he.le)
    let S (y : ZMod q) := ∑ i ∈ range H, χ (y + i)
    let T := t ^ 3 * u * Real.sqrt H
    have h1 : ‖∑ a ∈ P, ∑ j ∈ range B, S (x + a * j)‖ ≤ (P.card : ℝ) * B * T :=
      le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by unfold T; positivity)
        ((hχ.norm_shift_sum_pow_four_le x hHq hb4 hpr).trans (shifted_fourth ht0 he hb hp hl))
    have h2 : ‖∑ a ∈ P, ∑ j ∈ range B, (S x - S (x + a * j))‖ ≤ (P.card : ℝ) * B * T := by
      rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro a ha
      conv_rhs => rw [← card_range B, ← nsmul_eq_mul, ← sum_const]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro j hj
      have hs := hshift a ha j (mem_range.mp hj)
      have hlt : a * j < H := by
        have : (0 : ℕ) < H := by exact_mod_cast hH
        omega
      have hle : ((a * j : ℕ) : ℝ) ≤ t ^ 10 := (Nat.cast_le.mpr hlt.le).trans hhi
      simpa only [Nat.cast_mul] using
        end_intervals (by positivity : 0 ≤ t ^ 3 * u) hs (ih _ hlt hle) x
    have h := (norm_add_le _ _).trans (add_le_add h2 h1)
    simp only [sum_sub_distrib, sub_add_cancel, sum_const, card_range, nsmul_eq_mul, norm_mul,
      Complex.norm_natCast] at h
    apply le_of_mul_le_mul_left _ hpos
    unfold T S at h
    linarith


/-- For every positive `ε` and all sufficiently large levels `q`, the sum
of a primitive character over any interval of length `H ≤ q^(5/8)` has
absolute value at most `2 q^(3/16 + ε) √H`. -/
public theorem eventually_burgess_short {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ H : ℕ, (H : ℝ) ≤ (q : ℝ) ^ (5 / 8 : ℝ) → ∀ x : ZMod q,
        ‖∑ i ∈ range H, χ (x + i)‖ ≤ 2 * (q : ℝ) ^ (3 / 16 + ε) * Real.sqrt H := by
  have ht : Tendsto (fun q : ℕ => (q : ℝ) ^ (1 / 16 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 32, loss_small (by norm_num : (0 : ℝ) < 1 / 8),
    loss_small (show 0 < ε * 4 by positivity), eventually_ge_atTop 1] with q hq hd hl hq1
  intro _ χ hχ H hH x
  have hq' : (0 : ℝ) < q := by positivity
  have hq'' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  let t := (q : ℝ) ^ (1 / 16 : ℝ)
  have he : t ^ 16 = (q : ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast hq'.le]
    norm_num
  have hsmall : 512 * Real.log q * q.divisors.card ≤ t ^ 2 := by
    have h1 : (1 : ℝ) ≤ q.divisors.card := by
      exact_mod_cast card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩
    have hl := Real.log_natCast_nonneg q
    calc
      _ ≤ 460 * 1024 * Real.log q * (q.divisors.card : ℝ) ^ 6 := by
        gcongr
        · norm_num
        · exact le_self_pow₀ h1 (by decide)
      _ ≤ (q : ℝ) ^ (1 / 8 : ℝ) := hd
      _ = t ^ 2 := by unfold t; rw [← Real.rpow_mul_natCast hq'.le]; norm_num
  have hlarge : (H : ℝ) ≤ t ^ 10 := by
    unfold t
    rw [← Real.rpow_mul_natCast hq'.le]
    norm_num
    exact hH
  rw [Real.rpow_add hq', show (q : ℝ) ^ (3 / 16 : ℝ) = t ^ 3 by
    unfold t; rw [← Real.rpow_mul_natCast hq'.le]; norm_num]
  apply short_interval hχ hq he (Real.one_le_rpow hq'' hε.le) hsmall _ hlarge
  rw [← Real.rpow_mul_natCast hq'.le]
  simpa using hl

end DirichletCharacter
