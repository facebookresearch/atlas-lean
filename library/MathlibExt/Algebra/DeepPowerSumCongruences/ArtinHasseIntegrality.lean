/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.DeepPowerSumCongruences.ArtinHasse
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.RationalBinomialDenominator

/-!
# Integrality of the Artin–Hasse exponential

In the finite product of `artinHasse_eq_prod_one_sub_pow`, each exponent has denominator
prime to $p$. We identify each factor's coefficients by the differential equation for the
binomial series, then apply `MathlibExt.NumberTheory.rational_binomial_denominator`.

## References

* [S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
  Congruences* (§3.6, Proposition 27 and Corollary 29, pp. 17–18)][anni2024deep].
-/

namespace MetaMathlibExt

open PowerSeries

-- The differential equation (1 + X) f' = a f gives the binomial recurrence.
private theorem coeff_exp_smul_log (a : ℚ) (n : ℕ) :
    coeff n ((exp ℚ).subst (a • log ℚ)) = Ring.choose a n := by
  let f : PowerSeries ℚ := (exp ℚ).subst (a • log ℚ)
  have h0 : constantCoeff (a • log ℚ) = 0 := by simp [← coeff_zero_eq_constantCoeff_apply]
  have hd : derivative f * (1 + X) = a • f := by
    unfold f
    rw [derivative_subst (.of_constantCoeff_zero' h0), derivative_exp, Derivation.map_smul,
      mul_assoc, smul_mul_assoc, derivative_log_mul_one_add_X, mul_smul_comm, mul_one]
  change coeff n f = _
  induction n with
  | zero =>
    unfold f
    rw [coeff_zero_eq_constantCoeff, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero h0, constantCoeff_exp, map_one,
      Ring.choose_zero_right]
  | succ n ih =>
    have hX : coeff n (derivative f * X) = coeff n f * n := by
      cases n with
      | zero => simp
      | succ k => rw [coeff_succ_mul_X, coeff_derivative, Nat.cast_succ]
    have h := congrArg (coeff n) hd
    rw [mul_add, mul_one, map_add, coeff_derivative, hX, coeff_smul, smul_eq_mul, ih] at h
    have hc := Ring.choose_smul_choose a (Nat.le_succ n)
    rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_succ, Nat.succ_eq_add_one,
      Nat.add_sub_cancel_left, Ring.choose_one_right] at hc
    apply mul_right_cancel₀ (show (n : ℚ) + 1 ≠ 0 by positivity)
    linear_combination h - hc

-- Substitute -X^d into the binomial series. The logarithm in the product formula is
-- written with coefficients -d/m at positive multiples m of d.
private theorem coeff_artinHasseFactor (a : ℚ) {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    coeff n ((exp ℚ).subst (mk fun m : ℕ =>
      if m ≠ 0 ∧ d ∣ m then a * (-(d : ℚ) / m) else 0)) =
      if d ∣ n then (-1 : ℚ) ^ (n / d) * Ring.choose a (n / d) else 0 := by
  have hlog : (mk fun m : ℕ => if m ≠ 0 ∧ d ∣ m then a * (-(d : ℚ) / m) else 0) =
      (rescale (-1 : ℚ) (a • log ℚ)).subst (X ^ d : PowerSeries ℚ) := by
    ext m
    rw [coeff_mk, coeff_subst_X_pow hd, Algebra.algebraMap_self_apply]
    by_cases hm : d ∣ m
    · obtain ⟨k, rfl⟩ := hm
      rw [Nat.mul_div_cancel_left _ hd.bot_lt, coeff_rescale, coeff_smul, coeff_log]
      by_cases hk : k = 0
      · simp [hk]
      rw [ite_eq_left ⟨mul_ne_zero hd hk, dvd_mul_right _ _⟩, ite_eq_left (dvd_mul_right _ _),
        ite_eq_right hk, Algebra.algebraMap_self_apply, smul_eq_mul, pow_succ, Nat.cast_mul]
      have hs : (-1 : ℚ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
      field_simp
      linear_combination a * hs
    · simp [hm]
  have hg : HasSubst (a • log ℚ) := HasSubst.log.smul' a
  have hr : HasSubst (rescale (-1 : ℚ) (a • log ℚ)) :=
    .of_constantCoeff_zero' (by simp [← coeff_zero_eq_constantCoeff_apply])
  rw [hlog, ← subst_comp_subst_apply hr (HasSubst.X_pow hd), rescale_eq_subst,
    ← subst_comp_subst_apply hg (HasSubst.smul_X' _), ← rescale_eq_subst,
    coeff_subst_X_pow hd, Algebra.algebraMap_self_apply, coeff_rescale, coeff_exp_smul_log]

/-- **The Artin–Hasse exponential has $p$-integral coefficients.** Let $p$ be a prime and let
$F(z) = \exp\big(\sum_{j \ge 0} z^{p^j} / p^j\big) \in \mathbb{Q}[[z]]$ be the Artin–Hasse
exponential. For every $n \ge 0$, the coefficient of $z^n$ in $F$, written in lowest terms, has a
denominator not divisible by $p$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Corollary 29 (`integers-2024-A46-cor-29`). -/
public theorem artinHasse_coeff_den_not_dvd (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ¬ p ∣ (PowerSeries.coeff n (PowerSeries.subst
      (PowerSeries.mk fun m : ℕ => if p ^ Nat.log p m = m then (m : ℚ)⁻¹ else 0)
      (PowerSeries.exp ℚ) : PowerSeries ℚ)).den := by
  have h := congrArg (fun P : Polynomial ℚ => P.coeff n) (artinHasse_eq_prod_one_sub_pow p n)
  simp only [coeff_trunc, Nat.lt_succ_self, ↓reduceIte] at h
  rw [h, ← Rat.padicValuation_le_one_iff, ← Valuation.mem_integer_iff, coeff_prod]
  let R := (Rat.padicValuation p).integer
  refine R.sum_mem fun l _ => R.prod_mem fun d hd => ?_
  obtain ⟨hd, hpd⟩ := Finset.mem_filter.mp hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hd).1
  rw [coeff_artinHasseFactor _ hd0]
  split
  · refine R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) _) ?_
    rcases Nat.eq_zero_or_pos (l d / d) with hk | hk
    · rw [hk, Ring.choose_zero_right]
      exact R.one_mem
    rw [Valuation.mem_integer_iff, Rat.padicValuation_le_one_iff,
      (MathlibExt.NumberTheory.rational_binomial_denominator _ _ p hk).1]
    refine fun hp => hpd (hp.trans ?_)
    simpa only [Rat.divInt_eq_div, Int.cast_neg, Int.cast_natCast, Int.natCast_dvd_natCast] using
      Rat.den_dvd (-ArithmeticFunction.moebius d) d
  · exact R.zero_mem

end MetaMathlibExt
