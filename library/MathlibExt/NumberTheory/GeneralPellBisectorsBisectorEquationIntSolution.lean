/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralPellBisectors
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Diophantine.BisectorEquationIntZero
import MathlibExt.NumberTheory.GeneralPellBisectorsRatSolution
import MathlibExt.NumberTheory.NegativePellDivisibility
import MathlibExt.NumberTheory.GeneralPellBisectorsNegPellFDvdIff
import MathlibExt.NumberTheory.NegativePellSequences
import MathlibExt.NumberTheory.NegativePellAdditionFormulas


/-!
# Integer solutions of the bisector equation

This module reduces nontrivial integer solutions to a common integral negative Pell equation
and proves their classification in terms of the fundamental negative Pell sequences.

## References

- Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
  Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 3.
-/

namespace MetaMathlibExt

private theorem integral_second_coordinate (d : ℕ) (hsq : Squarefree d) (a : ℤ)
    (y : ℚ) (h : (a : ℚ) ^ 2 - d * y ^ 2 = -1) : ∃ z : ℤ, (z : ℚ) = y := by
  have hrel : (d : ℚ) * (y.num : ℚ) ^ 2 =
      ((a : ℚ) ^ 2 + 1) * (y.den : ℚ) ^ 2 := by
    rw [← y.mul_den_eq_num, mul_pow]
    linear_combination -(y.den : ℚ) ^ 2 * h
  have hrelZ : (d : ℤ) * y.num ^ 2 = (a ^ 2 + 1) * (y.den : ℤ) ^ 2 := by
    exact_mod_cast hrel
  have hrelN : d * y.num.natAbs ^ 2 = (a.natAbs ^ 2 + 1) * y.den ^ 2 := by
    have hrelAbs : (d : ℤ) * (y.num.natAbs : ℤ) ^ 2 =
        ((a.natAbs : ℤ) ^ 2 + 1) * (y.den : ℤ) ^ 2 := by
      simpa only [Int.natCast_natAbs, sq_abs] using hrelZ
    exact_mod_cast hrelAbs
  have hdenDvd : y.den ^ 2 ∣ d :=
    (y.reduced.symm.pow 2 2).dvd_of_dvd_mul_right
      (hrelN.symm ▸ dvd_mul_left (y.den ^ 2) (a.natAbs ^ 2 + 1))
  have hden : y.den = 1 := Nat.isUnit_iff.mp (hsq y.den (by simpa [pow_two] using hdenDvd))
  exact ⟨y.num, (Rat.den_eq_one_iff y).mp hden⟩

private theorem integral_pell_reduction (a b c : ℤ) (hab : |a| ≠ |b|)
    (h : (a - c) ^ 2 * (b ^ 2 + 1) = (b - c) ^ 2 * (a ^ 2 + 1)) :
    ∃ d : ℕ, 1 < d ∧ Squarefree d ∧ ∃ u v : ℤ,
      a ^ 2 - d * u ^ 2 = -1 ∧ b ^ 2 - d * v ^ 2 = -1 := by
  have ha : a ≠ 0 := fun ha => hab (bisector_equation_int_zero a b c (Or.inl ha) h)
  have habQ : |(a : ℚ)| ≠ |(b : ℚ)| := by exact_mod_cast hab
  have hQ : ((a : ℚ) - c) ^ 2 * ((b : ℚ) ^ 2 + 1) =
      ((b : ℚ) - c) ^ 2 * ((a : ℚ) ^ 2 + 1) := by exact_mod_cast h
  obtain ⟨d, hd0, hsq, a₂, b₂, ha₂, hb₂, -⟩ :=
    bisector_equation_rat_solution a b c habQ hQ
  obtain ⟨u, hu⟩ := integral_second_coordinate d hsq a a₂ ha₂
  obtain ⟨v, hv⟩ := integral_second_coordinate d hsq b b₂ hb₂
  rw [← hu] at ha₂
  rw [← hv] at hb₂
  have hpa : a ^ 2 - d * u ^ 2 = -1 := by exact_mod_cast ha₂
  have hpb : b ^ 2 - d * v ^ 2 = -1 := by exact_mod_cast hb₂
  have hd : 1 < d := by
    by_contra! hd
    have hd1 : d = 1 := by omega
    rw [hd1, Nat.cast_one, one_mul] at hpa
    have hprod : (u - a) * (u + a) = 1 := by linear_combination -hpa
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hprod with hp | hp
    · rw [hp, one_mul] at hprod
      exact ha (by omega)
    · rw [hp, neg_one_mul] at hprod
      exact ha (by omega)
  exact ⟨d, hd, hsq, u, v, hpa, hpb⟩

private theorem negative_pell_slope_mono (d x y X Y : ℤ)
    (hx : 0 ≤ x) (hX : 0 ≤ X) (hy : 0 ≤ y) (hY : 0 ≤ Y)
    (h : x ^ 2 - d * y ^ 2 = -1) (hf : X ^ 2 - d * Y ^ 2 = -1)
    (hle : Y ≤ y) : X * y ≤ x * Y ∧ (Y < y → X * y < x * Y) := by
  have hid : (x * Y) ^ 2 - (X * y) ^ 2 = y ^ 2 - Y ^ 2 := by
    linear_combination Y ^ 2 * h - y ^ 2 * hf
  have hsq := (sq_le_sq₀ hY hy).2 hle
  refine ⟨(sq_le_sq₀ (mul_nonneg hX hy) (mul_nonneg hx hY)).1 (by omega), ?_⟩
  intro hlt
  have hsq' := (sq_lt_sq₀ hY hy).2 hlt
  exact (sq_lt_sq₀ (mul_nonneg hX hy) (mul_nonneg hx hY)).1 (by omega)

private theorem negative_pell_positive_powers (d : ℕ) (hd : 1 < d) (x y : ℕ)
    (hx : 0 < x) (hy : 0 < y) (h : x ^ 2 + 1 = d * y ^ 2) :
    ∃ k : ℕ, Odd k ∧ (x : ℤ) = negPellF d k ∧ (y : ℤ) = negPellG d k := by
  induction y using Nat.strong_induction_on generalizing x with
  | ind y ih =>
    obtain ⟨hY, hFund⟩ := negPellFund_spec ⟨y, hy, x, h⟩
    have hX : 0 < negPellFundX d := by
      have hYsq : 1 ≤ negPellFundY d ^ 2 := by nlinarith
      have hmul := Nat.mul_le_mul_left d hYsq
      nlinarith
    have hmin := negPellFundY_le hy ⟨x, h⟩
    by_cases heq : y = negPellFundY d
    · have hxeq : x = negPellFundX d := by rw [heq] at h; nlinarith
      refine ⟨1, by decide, ?_, ?_⟩
      · simpa [hxeq] using (negPell_succ d 0).1.symm
      · simpa [heq] using (negPell_succ d 0).2.symm
    · have hlt : negPellFundY d < y := by omega
      let X : ℤ := negPellFundX d
      let Y : ℤ := negPellFundY d
      let D : ℤ := d
      let a : ℤ := x
      let b : ℤ := y
      have hX' : 0 < X := by dsimp [X]; exact_mod_cast hX
      have hY' : 0 < Y := by dsimp [Y]; exact_mod_cast hY
      have ha : 0 < a := by dsimp [a]; exact_mod_cast hx
      have hb : 0 < b := by dsimp [b]; exact_mod_cast hy
      have hf : X ^ 2 - D * Y ^ 2 = -1 := by
        have hh : X ^ 2 + 1 = D * Y ^ 2 := by dsimp [X, Y, D]; exact_mod_cast hFund
        linarith
      have hn : a ^ 2 - D * b ^ 2 = -1 := by
        have hh : a ^ 2 + 1 = D * b ^ 2 := by dsimp [a, b, D]; exact_mod_cast h
        linarith
      have hlt' : Y < b := by dsimp [Y, b]; exact_mod_cast hlt
      have hslope := (negative_pell_slope_mono D a b X Y ha.le hX'.le hb.le hY'.le
        hn hf hlt'.le).2 hlt'
      let A := X ^ 2 + D * Y ^ 2
      let B := 2 * X * Y
      let p := a * A - D * b * B
      let q := b * A - a * B
      have hA : 0 < A := by dsimp [A]; positivity
      have hB : 0 < B := by dsimp [B]; positivity
      have hunit : A ^ 2 - D * B ^ 2 = 1 := by
        dsimp [A, B]
        linear_combination (X ^ 2 - D * Y ^ 2 - 1) * hf
      have hpell : p ^ 2 - D * q ^ 2 = -1 := by
        dsimp [p, q]
        linear_combination (A ^ 2 - D * B ^ 2) * hn - hunit
      have hqpos : 0 < q := by
        have hid : (b * A) ^ 2 - (a * B) ^ 2 = b ^ 2 + B ^ 2 := by
          linear_combination b ^ 2 * hunit - B ^ 2 * hn
        have hsq : (a * B) ^ 2 < (b * A) ^ 2 := by nlinarith
        have hltprod := (sq_lt_sq₀ (mul_pos ha hB).le (mul_pos hb hA).le).1 hsq
        dsimp [q]
        omega
      have hqlt : q < b := by
        dsimp [q, A, B]
        nlinarith [mul_neg_of_pos_of_neg hX' (sub_neg.mpr hslope)]
      have hqnorm : p.natAbs ^ 2 + 1 = d * q.toNat ^ 2 := by
        have hh : (p.natAbs : ℤ) ^ 2 + 1 = (d : ℤ) * (q.toNat : ℤ) ^ 2 := by
          simpa only [Int.natCast_natAbs, sq_abs, Int.toNat_of_nonneg hqpos.le] using
            (show p ^ 2 + 1 = D * q ^ 2 by linarith)
        exact_mod_cast hh
      have hqnat : 0 < q.toNat := by omega
      have hqmin := negPellFundY_le hqnat ⟨p.natAbs, hqnorm⟩
      have hqmin' : Y ≤ q := by
        have hh : (negPellFundY d : ℤ) ≤ (q.toNat : ℤ) := by exact_mod_cast hqmin
        simpa only [Int.toNat_of_nonneg hqpos.le] using hh
      have hppos : 0 < p := by
        by_contra! hpn
        have hpneg : 0 ≤ -p := by omega
        have hpnorm : (-p) ^ 2 - D * q ^ 2 = -1 := by simpa using hpell
        have hr := (negative_pell_slope_mono D (-p) q X Y hpneg hX'.le hqpos.le
          hY'.le hpnorm hf hqmin').1
        have hreconstruct : b = p * B + q * A := by
          dsimp [p, q]
          linear_combination -b * hunit
        dsimp [A, B] at hreconstruct
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hX'.le (show X * q + p * Y ≤ 0 by linarith)]
      have hpnat : 0 < p.natAbs := by omega
      obtain ⟨k, hk, hpk, hqk⟩ := ih q.toNat (by omega) p.natAbs hpnat hqnat hqnorm
      have hpk' : p = negPellF d k := by
        simpa only [Int.natCast_natAbs, abs_of_pos hppos] using hpk
      have hqk' : q = negPellG d k := by
        simpa only [Int.toNat_of_nonneg hqpos.le] using hqk
      have hF1 : negPellF d 1 = X := by simpa [X] using (negPell_succ d 0).1
      have hG1 : negPellG d 1 = Y := by simpa [Y] using (negPell_succ d 0).2
      have hAeq : A = negPellF d 2 := by
        rw [(negPell_add d 1 1).1, hF1, hG1]
        dsimp [A, D]
        ring
      have hBeq : B = negPellG d 2 := by
        rw [(negPell_add d 1 1).2, hF1, hG1]
        dsimp [B]
        ring
      refine ⟨k + 2, hk.add_even (by decide), ?_, ?_⟩
      · rw [(negPell_add d k 2).1, ← hpk', ← hqk', ← hAeq, ← hBeq]
        change a = p * A + D * q * B
        dsimp [p, q]
        linear_combination -a * hunit
      · rw [(negPell_add d k 2).2, ← hpk', ← hqk', ← hAeq, ← hBeq]
        change b = p * B + q * A
        dsimp [p, q]
        linear_combination -b * hunit

private theorem bisector_positive_third (a b c : ℤ) (ha : 0 < a) (hab : a < |b|)
    (h : (a - c) ^ 2 * (b ^ 2 + 1) = (b - c) ^ 2 * (a ^ 2 + 1)) : 0 < c := by
  have hne : a ≠ b := by intro heq; subst b; simp [abs_of_pos ha] at hab
  have hfact : (a - b) * ((a + b) * (c ^ 2 - 1) - 2 * c * (a * b - 1)) = 0 := by
    linear_combination -h
  have hrel := (mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr hne)
  have hc : c ≠ 0 := by
    intro hc
    rw [hc] at hrel
    have hb : b = -a := by linarith
    simp [hb, abs_of_pos ha] at hab
  by_contra! hcn
  have hcneg : c < 0 := lt_of_le_of_ne hcn hc
  have hcsq : 0 ≤ c ^ 2 - 1 := by nlinarith
  rcases le_total 0 b with hb | hb
  · have hba : a < b := by simpa [abs_of_nonneg hb] using hab
    have habpos : 0 < a * b - 1 := by nlinarith
    have hp := mul_nonneg (show 0 ≤ a + b by omega) hcsq
    have hn := mul_neg_of_neg_of_pos (show 2 * c < 0 by omega) habpos
    linarith
  · have hba : b < -a := by
      have hh : a < -b := by simpa [abs_of_nonpos hb] using hab
      omega
    have habneg : a * b - 1 < 0 := by nlinarith
    have hn := mul_nonpos_of_nonpos_of_nonneg (show a + b ≤ 0 by omega) hcsq
    have hp := mul_pos_of_neg_of_neg (show 2 * c < 0 by omega) habneg
    linarith

private theorem bisector_negative_pell_cross (d k l : ℕ) (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (hk : Odd k) (hl : Odd l)
    (hkl : k < l) (e c : ℤ) (he : e = 1 ∨ e = -1)
    (h : (negPellF d k - c) ^ 2 * ((e * negPellF d l) ^ 2 + 1) =
      (e * negPellF d l - c) ^ 2 * (negPellF d k ^ 2 + 1)) :
    (e = 1 ∧ c * (negPellG d l + negPellG d k) = negPellG d (k + l)) ∨
      (e = -1 ∧ c * (negPellG d l - negPellG d k) = negPellG d (k + l)) := by
  obtain ⟨hnorm, hGmono, hFmono, -⟩ := negPell_sequences_basic d hd hneg
  have hkpos : 0 < k := hk.pos
  have hlpos : 0 < l := hl.pos
  have hg (r : ℕ) (hr : 0 < r) : 0 < negPellG d r := by simpa using hGmono hr
  have hf (r : ℕ) (hr : 0 < r) : 0 < negPellF d r :=
    lt_of_lt_of_le (hg r hr) (negPellG_le_negPellF d hd hneg r).1
  have hFkFl : negPellF d k < negPellF d l := hFmono hkpos hlpos hkl
  have hGlGk : negPellG d k < negPellG d l := hGmono hkl
  have hab : negPellF d k < |e * negPellF d l| := by
    rcases he with rfl | rfl <;> simpa [abs_of_pos (hf l hlpos)] using hFkFl
  have hcpos := bisector_positive_third _ _ _ (hf k hkpos) hab h
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have hnk : negPellF d k ^ 2 - d * negPellG d k ^ 2 = -1 := by
    simpa [hk.neg_one_pow] using hnorm k
  have hnl : (e * negPellF d l) ^ 2 - d * negPellG d l ^ 2 = -1 := by
    simpa [mul_pow, he2, hl.neg_one_pow] using hnorm l
  have hsquare : ((negPellF d k - c) * negPellG d l) ^ 2 =
      ((e * negPellF d l - c) * negPellG d k) ^ 2 := by
    have hd0 : (d : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hd0
    linear_combination h - (negPellF d k - c) ^ 2 * hnl +
      (e * negPellF d l - c) ^ 2 * hnk
  have hstrict : negPellF d k * negPellG d l < negPellF d l * negPellG d k :=
    (negative_pell_slope_mono d (negPellF d l) (negPellG d l)
      (negPellF d k) (negPellG d k) (hf l hlpos).le (hf k hkpos).le
      (hg l hlpos).le (hg k hkpos).le (by simpa [mul_pow, he2] using hnl)
      hnk hGlGk.le).2 hGlGk
  have hcross :
      (e = 1 ∧ c * (negPellG d l + negPellG d k) = negPellG d (k + l)) ∨
      (e = -1 ∧ c * (negPellG d l - negPellG d k) = negPellG d (k + l)) := by
    rcases he with rfl | rfl
    · left
      refine ⟨rfl, ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with hh | hh
      · have hbad : c * (negPellG d l - negPellG d k) =
            negPellF d k * negPellG d l - negPellF d l * negPellG d k := by
          linear_combination -hh
        have hp := mul_pos hcpos (sub_pos.mpr hGlGk)
        linarith
      · rw [(negPell_add d k l).2]
        linear_combination -hh
    · right
      refine ⟨rfl, ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with hh | hh
      · rw [(negPell_add d k l).2]
        linear_combination -hh
      · have hbad : c * (negPellG d l + negPellG d k) =
            negPellF d k * negPellG d l - negPellF d l * negPellG d k := by
          linear_combination -hh
        have hp := mul_pos hcpos (add_pos (hg l hlpos) (hg k hkpos))
        linarith
  exact hcross

private theorem bisector_normalized_indices (d k l : ℕ) (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (hk : Odd k) (hl : Odd l)
    (hkl : k < l) (e c : ℤ) (he : e = 1 ∨ e = -1)
    (h : (negPellF d k - c) ^ 2 * ((e * negPellF d l) ^ 2 + 1) =
      (e * negPellF d l - c) ^ 2 * (negPellF d k ^ 2 + 1)) :
    ((∃ m n : ℕ, 0 < m ∧ 0 < n ∧ k = (2 * m - 1) * (2 * n - 1) ∧
        l = (2 * m - 1) * (2 * n + 1) ∧ e = 1 ∧
        c = negPellG d ((2 * m - 1) * (2 * n)) / negPellG d (2 * m - 1)) ∨
      ∃ n : ℕ, 0 < n ∧ d = 2 ∧ k = 2 * n - 1 ∧ l = 2 * n + 1 ∧ e = -1 ∧
        c = negPellF 2 (2 * n)) := by
  obtain ⟨-, hGmono, -, -⟩ := negPell_sequences_basic d hd hneg
  have hg (r : ℕ) (hr : 0 < r) : 0 < negPellG d r := by simpa using hGmono hr
  have hf (r : ℕ) (hr : 0 < r) : 0 < negPellF d r :=
    lt_of_lt_of_le (hg r hr) (negPellG_le_negPellF d hd hneg r).1
  have hcross := bisector_negative_pell_cross d k l hd hneg hk hl hkl e c he h
  have hkmod := Nat.odd_iff.mp hk
  have hlmod := Nat.odd_iff.mp hl
  let i := (l - k) / 2
  let j := (l + k) / 2
  have hipos : 0 < i := by dsimp [i]; omega
  have hij : i < j := by dsimp [i, j]; omega
  have hjpos : 0 < j := by omega
  have hkidx : k = j - i := by dsimp [i, j]; omega
  have hlidx : l = j + i := by dsimp [i, j]; omega
  have hsumidx : k + l = 2 * j := by dsimp [j]; omega
  have hpar : (i % 2 = 0 ∧ j % 2 = 1) ∨ (i % 2 = 1 ∧ j % 2 = 0) := by
    have : j + i = l := hlidx.symm
    omega
  obtain ⟨-, -, hsum, hdiff⟩ := negPell_sum_difference_formulas d hneg j i hij
  have hdouble := (negPell_addition_formulas d hneg j j le_rfl).2.2.2.2.2
  rcases hcross with ⟨heq, hc⟩ | ⟨heq, hc⟩
  · rw [hsumidx, hlidx, hkidx, hsum, hdouble] at hc
    rcases hpar with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [ite_eq_left hi] at hc
      have hcF : c * negPellF d i = negPellF d j := by
        apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℤ) ≠ 0) (hg j hjpos).ne')
        linear_combination hc
      have hdiv : negPellF d i ∣ negPellF d j := ⟨c, by linear_combination -hcF⟩
      rcases (negPellF_dvd_iff d hd hneg j i hipos hij.le).1 hdiv with ⟨-, hi1⟩ | ⟨hdiv, -⟩
      · omega
      · obtain ⟨q, hq⟩ := hdiv
        have hmod := congrArg (fun r : ℕ => r % 2) hq
        rw [Nat.mul_mod, hi] at hmod
        omega
    · rw [ite_eq_right (by omega : ¬i % 2 = 0)] at hc
      have hcG : c * negPellG d i = negPellG d j := by
        apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℤ) ≠ 0) (hf j hjpos).ne')
        linear_combination hc
      have hdiv : negPellG d i ∣ negPellG d j := ⟨c, by linear_combination -hcG⟩
      obtain ⟨q, hq⟩ := (negPellG_dvd_iff d hd hneg j i hipos hij.le).1 hdiv
      have hmod := congrArg (fun r : ℕ => r % 2) hq
      rw [Nat.mul_mod, hi] at hmod
      have hqeven : q % 2 = 0 := by omega
      have hqpos : 1 < q := by nlinarith only [hq, hij, hipos]
      let m := (i + 1) / 2
      let n := q / 2
      have hm : 0 < m := by dsimp [m]; omega
      have hn : 0 < n := by dsimp [n]; omega
      have hmi : 2 * m - 1 = i := by dsimp [m]; omega
      have hnq : 2 * n = q := by dsimp [n]; omega
      have hkform : k = (2 * m - 1) * (2 * n - 1) := by
        rw [hmi, hnq]
        have ht : q - 1 + 1 = q := by omega
        have ht' : j - i + i = j := by omega
        nlinarith only [hq, hkidx, ht, ht']
      have hlform : l = (2 * m - 1) * (2 * n + 1) := by
        rw [hmi, show 2 * n + 1 = q + 1 by omega]
        nlinarith only [hq, hlidx]
      left
      refine ⟨m, n, hm, hn, hkform, hlform, heq, ?_⟩
      rw [hmi, hnq, ← hq]
      exact (Int.ediv_eq_of_eq_mul_left (hg i hipos).ne' (by linear_combination -hcG)).symm
  · rw [hsumidx, hlidx, hkidx, hdiff, hdouble] at hc
    rcases hpar with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [ite_eq_left hi] at hc
      have hcG : c * negPellG d i = negPellG d j := by
        apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℤ) ≠ 0) (hf j hjpos).ne')
        linear_combination hc
      have hdiv : negPellG d i ∣ negPellG d j := ⟨c, by linear_combination -hcG⟩
      obtain ⟨q, hq⟩ := (negPellG_dvd_iff d hd hneg j i hipos hij.le).1 hdiv
      have hmod := congrArg (fun r : ℕ => r % 2) hq
      rw [Nat.mul_mod, hi] at hmod
      omega
    · rw [ite_eq_right (by omega : ¬i % 2 = 0)] at hc
      have hcF : c * negPellF d i = negPellF d j := by
        apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℤ) ≠ 0) (hg j hjpos).ne')
        linear_combination hc
      have hdiv : negPellF d i ∣ negPellF d j := ⟨c, by linear_combination -hcF⟩
      rcases (negPellF_dvd_iff d hd hneg j i hipos hij.le).1 hdiv with ⟨hd2, hi1⟩ | ⟨hdiv, hodd⟩
      · right
        let n := j / 2
        have hn : 0 < n := by dsimp [n]; omega
        have hjn : j = 2 * n := by dsimp [n]; omega
        have hceq : c = negPellF 2 (2 * n) := by
          rw [hi1, hd2, negPellF_two_one.1, mul_one] at hcF
          simpa [hjn, hd2] using hcF
        exact ⟨n, hn, hd2, by omega, by omega, heq, hceq⟩
      · obtain ⟨q, hq⟩ := hdiv
        rw [hq, Nat.mul_div_cancel_left _ hipos] at hodd
        have hqodd := Nat.odd_iff.mp hodd
        have hmod := congrArg (fun r : ℕ => r % 2) hq
        rw [Nat.mul_mod, hi, hqodd] at hmod
        omega

private theorem negative_pell_absolute_power (d : ℕ) (hd : 1 < d) (a u : ℤ)
    (ha : a ≠ 0) (h : a ^ 2 - d * u ^ 2 = -1) :
    ∃ k : ℕ, Odd k ∧ |a| = negPellF d k := by
  have hu : u ≠ 0 := by
    intro hu
    rw [hu] at h
    nlinarith only [h, sq_nonneg a]
  have hn : a.natAbs ^ 2 + 1 = d * u.natAbs ^ 2 := by
    have hh : (a.natAbs : ℤ) ^ 2 + 1 = (d : ℤ) * (u.natAbs : ℤ) ^ 2 := by
      simpa only [Int.natCast_natAbs, sq_abs] using (show a ^ 2 + 1 = d * u ^ 2 by omega)
    exact_mod_cast hh
  obtain ⟨k, hk, hak, -⟩ := negative_pell_positive_powers d hd a.natAbs u.natAbs
    (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hu) hn
  exact ⟨k, hk, by simpa only [Int.natCast_natAbs] using hak⟩

private theorem bisector_ordered_pell_classification (d : ℕ) (hd : 1 < d)
    (a b c u v : ℤ) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : |a| < |b|) (ha : a ^ 2 - d * u ^ 2 = -1)
    (hb : b ^ 2 - d * v ^ 2 = -1)
    (h : (a - c) ^ 2 * (b ^ 2 + 1) = (b - c) ^ 2 * (a ^ 2 + 1)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ((∃ m n : ℕ, 0 < m ∧ 0 < n ∧
          (a, b, c) = (s * negPellF d ((2 * m - 1) * (2 * n - 1)),
            s * negPellF d ((2 * m - 1) * (2 * n + 1)),
            s * (negPellG d ((2 * m - 1) * (2 * n)) / negPellG d (2 * m - 1)))) ∨
        ∃ n : ℕ, 0 < n ∧ d = 2 ∧
          (a, b, c) = (s * negPellF 2 (2 * n - 1), -(s * negPellF 2 (2 * n + 1)),
            s * negPellF 2 (2 * n))) := by
  have hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1 := ⟨a, u, ha⟩
  obtain ⟨k, hk, hak⟩ := negative_pell_absolute_power d hd a u ha0 ha
  obtain ⟨l, hl, hbl⟩ := negative_pell_absolute_power d hd b v hb0 hb
  obtain ⟨-, -, hFmono, -⟩ := negPell_sequences_basic d hd hneg
  have hkl : k < l := by
    by_contra! hle
    have hf := hFmono.monotoneOn hl.pos hk.pos hle
    rw [← hak, ← hbl] at hf
    omega
  obtain ⟨s, hs, has⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ a = s * negPellF d k := by
    by_cases hapos : 0 < a
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul, abs_of_pos hapos] using hak⟩
    · have haneg : a < 0 := by omega
      exact ⟨-1, Or.inr rfl, by
        simpa only [neg_one_mul, abs_of_neg haneg, neg_neg] using congrArg Neg.neg hak⟩
  obtain ⟨t, ht, hbt⟩ : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ b = t * negPellF d l := by
    by_cases hbpos : 0 < b
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul, abs_of_pos hbpos] using hbl⟩
    · have hbneg : b < 0 := by omega
      exact ⟨-1, Or.inr rfl, by
        simpa only [neg_one_mul, abs_of_neg hbneg, neg_neg] using congrArg Neg.neg hbl⟩
  let e := s * t
  have he : e = 1 ∨ e = -1 := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num [e]
  have hpoly : (negPellF d k - s * c) ^ 2 * ((e * negPellF d l) ^ 2 + 1) =
      (e * negPellF d l - s * c) ^ 2 * (negPellF d k ^ 2 + 1) := by
    rw [has, hbt] at h
    rcases hs with rfl | rfl
    · simpa only [e, one_mul] using h
    · dsimp [e]
      linear_combination h
  have hbeq : b = s * (e * negPellF d l) := by
    rcases hs with rfl | rfl <;> simp [e, hbt]
  rcases bisector_normalized_indices d k l hd hneg hk hl hkl e (s * c) he hpoly with
    ⟨m, n, hm, hn, hkm, hln, he1, hc⟩ | ⟨n, hn, hd2, hkm, hln, he1, hc⟩
  · refine ⟨s, hs, Or.inl ⟨m, n, hm, hn, ?_⟩⟩
    have hceq : c = s * (negPellG d ((2 * m - 1) * (2 * n)) / negPellG d (2 * m - 1)) := by
      rcases hs with rfl | rfl
      · simpa only [one_mul] using hc
      · simpa only [neg_one_mul, neg_neg] using congrArg Neg.neg hc
    rw [has, hbeq, he1, one_mul, hkm, hln, hceq]
  · refine ⟨s, hs, Or.inr ⟨n, hn, hd2, ?_⟩⟩
    have hceq : c = s * negPellF 2 (2 * n) := by
      rcases hs with rfl | rfl
      · simpa only [one_mul] using hc
      · simpa only [neg_one_mul, neg_neg] using congrArg Neg.neg hc
    rw [has, hbeq, he1, neg_one_mul, mul_neg, hd2, hkm, hln, hceq]

@[expose] public section

/-- **Integer solutions of the bisector equation.** For a natural number $d > 1$ such that
$x^2 - d y^2 = -1$ has an integer solution, let $(X, Y)$ be its solution in positive integers
with $Y$ least, and define integers $f^{(d)}_k$ and $g^{(d)}_k$ by
$f^{(d)}_k + g^{(d)}_k \sqrt{d} = (X + Y \sqrt{d})^k$ for natural numbers $k$. Let $a, b, c$ be
integers with $|a| \ne |b|$ and
$$(a - c)^2 (b^2 + 1) = (b - c)^2 (a^2 + 1).$$
Then there is $s \in \{1, -1\}$ such that one of the following holds: there are a square-free
natural number $d > 1$ for which $x^2 - d y^2 = -1$ has an integer solution and natural numbers
$m, n > 0$ such that $(a, b, c)$ or $(b, a, c)$ equals
$$s \left(f^{(d)}_{(2m-1)(2n-1)}, \ f^{(d)}_{(2m-1)(2n+1)}, \
g^{(d)}_{(2m-1) 2n} / g^{(d)}_{2m-1}\right);$$
or there is a natural number $n > 0$ such that $(a, b, c)$ or $(b, a, c)$ equals
$$s \left(f^{(2)}_{2n-1}, \ -f^{(2)}_{2n+1}, \ f^{(2)}_{2n}\right).$$

Here $g^{(d)}_{(2m-1) 2n} / g^{(d)}_{2m-1}$ is the integer quotient; the division is exact.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 3 (`integers-2024-A111-thm-3`). -/
public theorem bisector_equation_int_solution (a b c : ℤ) (hab : |a| ≠ |b|)
    (h : (a - c) ^ 2 * (b ^ 2 + 1) = (b - c) ^ 2 * (a ^ 2 + 1)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ((∃ d m n : ℕ, 1 < d ∧ Squarefree d ∧ (∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) ∧ 0 < m ∧
          0 < n ∧
          let t : ℤ × ℤ × ℤ := (s * negPellF d ((2 * m - 1) * (2 * n - 1)),
            s * negPellF d ((2 * m - 1) * (2 * n + 1)),
            s * (negPellG d ((2 * m - 1) * (2 * n)) / negPellG d (2 * m - 1)))
          (a, b, c) = t ∨ (b, a, c) = t) ∨
        ∃ n : ℕ, 0 < n ∧
          let t : ℤ × ℤ × ℤ := (s * negPellF 2 (2 * n - 1), -(s * negPellF 2 (2 * n + 1)),
            s * negPellF 2 (2 * n))
          (a, b, c) = t ∨ (b, a, c) = t)
    := by
  obtain ⟨d, hd, hsq, u, v, ha, hb⟩ := integral_pell_reduction a b c hab h
  have ha0 : a ≠ 0 := fun ha0 => hab (bisector_equation_int_zero a b c (Or.inl ha0) h)
  have hb0 : b ≠ 0 := fun hb0 => hab (bisector_equation_int_zero a b c (Or.inr hb0) h)
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · obtain ⟨s, hs, hc⟩ := bisector_ordered_pell_classification d hd a b c u v ha0 hb0 hlt ha hb h
    refine ⟨s, hs, ?_⟩
    rcases hc with ⟨m, n, hm, hn, ht⟩ | ⟨n, hn, -, ht⟩
    · exact Or.inl ⟨d, m, n, hd, hsq, ⟨a, u, ha⟩, hm, hn, Or.inl ht⟩
    · exact Or.inr ⟨n, hn, Or.inl ht⟩
  · obtain ⟨s, hs, hc⟩ :=
      bisector_ordered_pell_classification d hd b a c v u hb0 ha0 hlt hb ha h.symm
    refine ⟨s, hs, ?_⟩
    rcases hc with ⟨m, n, hm, hn, ht⟩ | ⟨n, hn, -, ht⟩
    · exact Or.inl ⟨d, m, n, hd, hsq, ⟨a, u, ha⟩, hm, hn, Or.inr ht⟩
    · exact Or.inr ⟨n, hn, Or.inr ht⟩


end

end MetaMathlibExt
