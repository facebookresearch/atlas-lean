/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.Analysis.CatalanDigammaSeries
public import MathlibExt.Analysis.CatalanDigammaNatSpecialization
public import MathlibExt.Analysis.CatalanSeriesSpecialValues
public import MathlibExt.Analysis.CentralBinomDigammaSeries
public import MathlibExt.Analysis.CentralBinomSeriesSpecialValues
public import MathlibExt.Analysis.HalfIntegerHarmonic
public import MathlibExt.Analysis.OddWeightedCatalanSeries
public import MathlibExt.Analysis.SpecialFunctions.Gamma.HalfIntegerShifts
public import MathlibExt.Analysis.NorlundSeriesTsumOddMulCatalanMulHarmonicSpecial
public import MathlibExt.Analysis.NorlundSeriesTsumCentralBinomDivChooseMulCentralBinomMulSq
public import MathlibExt.Analysis.NorlundSeriesTsumOddHarmonicDivAndCatalanMulHarmonicSpecial
public import MathlibExt.Analysis.NorlundSeriesTsumNatMulCatalanMulHarmonicSpecial
public import MathlibExt.Analysis.NorlundSeriesTsumOddMulCatalanMulHarmonicDivFourPowMulBinom
public import MathlibExt.Analysis.NorlundSeriesTsumNatMulCatalanMulHarmonicDivFourPowMulBinom
public import MathlibExt.Analysis.NorlundSeriesTsumCentralBinomMulOddHarmonicDivChooseMulCentralBinomMulSq
public import MathlibExt.Analysis.NorlundSeriesTsumTwoPowProdEqNegPiMulTan
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.BigOperators.Intervals
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import MathlibExt.Analysis.SpecialFunctions.Gamma.PolygammaOne
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Catalan series weighted by harmonic numbers of complex argument

`MetaMathlibExt.tsum_catalan_mul_harmonic_div_four_pow_mul_binom` follows by
differentiating the unweighted Catalan series in the right half-plane.
-/

open Filter Finset Topology

namespace MetaMathlibExt

@[expose] public section

section Helpers

private noncomputable def weight (n : ℕ) (z : ℂ) : ℂ :=
  (catalan n : ℂ) / 4 ^ n * ∏ j ∈ Icc 1 n, (j : ℂ) / (z + j)

private lemma weight_eq (n : ℕ) (z : ℂ) :
    weight n z = (catalan n : ℂ) / (4 ^ n * ∏ j ∈ Icc 1 n, (z + j) / j) := by
  rw [weight, div_mul_eq_div_div, div_eq_mul_inv ((catalan n : ℂ) / 4 ^ n),
    ← prod_inv_distrib]
  simp only [inv_div]

private lemma add_nat_ne {z : ℂ} (hz : 0 < z.re) (j : ℕ) : z + j ≠ 0 := by
  apply ne_of_apply_ne Complex.re
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re]
  positivity

private lemma not_neg_nat {z : ℂ} (hz : 0 < z.re) (j : ℕ) : z ≠ -(j : ℂ) := by
  intro h
  exact add_nat_ne hz j (by rw [h, neg_add_cancel])

private lemma summable_catalan_coeff :
    Summable (fun n : ℕ ↦ (catalan n : ℝ) / 4 ^ n) := by
  have h := tsum_odd_mul_catalan_div_four_pow_special.1
  have hs : Summable (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / (n + 1) * catalan n / 4 ^ n) := by
    by_contra hn
    rw [tsum_eq_zero_of_not_summable hn] at h
    have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hs
  have hn : 1 ≤ (2 * (n : ℝ) + 1) / (n + 1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hn) (by positivity)

private lemma weight_norm_le (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ‖weight n z‖ ≤ (catalan n : ℝ) / 4 ^ n := by
  have hp : (∏ j ∈ Icc 1 n, ‖(j : ℂ) / (z + j)‖) ≤ 1 := by
    refine prod_le_one₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_
    have h := Complex.re_le_norm (z + j)
    rw [Complex.add_re, Complex.natCast_re] at h
    rw [norm_div, Complex.norm_natCast, div_le_one (norm_pos_iff.mpr (add_nat_ne hz j))]
    linarith
  rw [weight, norm_mul, norm_prod, norm_div, norm_pow, Complex.norm_natCast,
    show ‖(4 : ℂ)‖ = 4 by norm_num]
  exact mul_le_of_le_one_right (by positivity) hp

private lemma weight_derivative (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (weight n)
      (-weight n z * (Complex.digamma (n + z + 1) - Complex.digamma (z + 1))) z := by
  have hp : HasDerivAt (fun w : ℂ ↦ ∏ j ∈ Icc 1 n, (j : ℂ) / (w + j))
      (-(∏ j ∈ Icc 1 n, (j : ℂ) / (z + j)) *
        (Complex.digamma (n + z + 1) - Complex.digamma (z + 1))) z := by
    induction n with
    | zero => simpa using hasDerivAt_const z (1 : ℂ)
    | succ n ih =>
      have hne : z + (n + 1 : ℂ) ≠ 0 := by simpa using add_nat_ne hz (n + 1)
      have hpos : 0 < ((n : ℂ) + z + 1).re := by
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
        positivity
      have hd := (hasDerivAt_const z (n + 1 : ℂ)).div
        ((hasDerivAt_id z).add_const (n + 1 : ℂ)) hne
      simp_rw [prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
      convert ih.mul hd using 1
      · funext w
        simp only [Pi.mul_apply, Pi.div_apply, id_eq, Nat.cast_succ]
      · simp only [Pi.div_apply, id_eq, Nat.cast_succ, zero_mul, zero_sub, mul_one]
        rw [show (n : ℂ) + 1 + z + 1 = ((n : ℂ) + z + 1) + 1 by ring,
          Complex.digamma_apply_add_one _ (not_neg_nat hpos),
          show (n : ℂ) + z + 1 = z + (n + 1) by ring]
        field_simp [hne]
        ring
  unfold weight
  convert hp.const_mul ((catalan n : ℂ) / 4 ^ n) using 1
  ring

private lemma digamma_derivative {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt Complex.digamma (∑' j : ℕ, 1 / ((j : ℂ) + z) ^ 2) z := by
  have hd := Complex.hasDerivAt_digamma_of_re_pos z hz
  have he : deriv Complex.digamma z = ∑' j : ℕ, 1 / ((j : ℂ) + z) ^ 2 := by
    simpa [iteratedDeriv_one] using Complex.iteratedDeriv_digamma (n := 1) (by omega) hz
  rwa [he] at hd

private lemma summable_sq_reciprocal (w : ℂ) :
    Summable (fun j : ℕ ↦ 1 / ((j : ℂ) + w) ^ 2) := by
  have hs := (Complex.summable_norm_one_div_add_nat_succ_sq (w - 1)).of_norm
  convert hs using 1
  funext j
  congr 2
  push_cast
  ring

private lemma closed_form_derivative {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ ↦ -2 * w * (Complex.digamma w - Complex.digamma (w + 1 / 2)))
      (-2 * (Complex.digamma z - Complex.digamma (z + 1 / 2)) -
        2 * z * ∑' j : ℕ, (1 / ((j : ℂ) + z) ^ 2 - 1 / ((j : ℂ) + z + 1 / 2) ^ 2)) z := by
  have hpos : 0 < (z + 1 / 2).re := by norm_num; linarith
  have hd := ((hasDerivAt_id z).const_mul (-2)).mul
    ((digamma_derivative hz).sub
      ((digamma_derivative hpos).comp z ((hasDerivAt_id z).add_const (1 / 2))))
  convert hd using 1
  · rfl
  · simp only [Pi.sub_apply, Function.comp_apply, id_eq, mul_one]
    have hs : Summable (fun j : ℕ ↦ 1 / ((j : ℂ) + z + 1 / 2) ^ 2) := by
      simpa only [add_assoc] using summable_sq_reciprocal (z + 1 / 2)
    rw [(summable_sq_reciprocal z).tsum_sub hs]
    simp only [add_assoc]
    ring

end Helpers

/-- **A Catalan series weighted by harmonic numbers of complex argument.** Let $z$ be a complex
number with $\operatorname{Re} z > 0$, let $\binom{n+z}{n} = \prod_{j=1}^{n} \frac{z + j}{j}$, let
$C_n$ be the $n$th Catalan number, $\psi$ the digamma function and $\gamma$ the Euler–Mascheroni
constant. Then
$$\sum_{n=0}^{\infty} \frac{C_n \bigl(\psi(n + z + 1) + \gamma\bigr)}{4^n \binom{n+z}{n}} =
2 \bigl(\psi(z) - \psi(z + \tfrac12)\bigr) \bigl(1 - z (\psi(z + 1) + \gamma)\bigr) +
2z \sum_{j=0}^{\infty} \Bigl(\frac{1}{(j + z)^2} - \frac{1}{(j + z + \frac12)^2}\Bigr).$$

In terms of $H_\alpha = \psi(\alpha + 1) + \gamma$, the summand is
$C_n H_{n+z} / (4^n \binom{n+z}{n})$.

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 4, identity (10)
(`integers-2025-A18-thm-4`). -/
public theorem tsum_catalan_mul_harmonic_div_four_pow_mul_binom {z : ℂ} (hz : 0 < z.re) :
    ∑' n : ℕ, (catalan n : ℂ) * (Complex.digamma (n + z + 1) + Real.eulerMascheroniConstant) /
        (4 ^ n * ∏ j ∈ Finset.Icc 1 n, (z + j) / j) =
      2 * (Complex.digamma z - Complex.digamma (z + 1 / 2)) *
          (1 - z * (Complex.digamma (z + 1) + Real.eulerMascheroniConstant)) +
        2 * z * ∑' j : ℕ, (1 / ((j : ℂ) + z) ^ 2 - 1 / ((j : ℂ) + z + 1 / 2) ^ 2) := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : (fun w : ℂ ↦ ∑' n : ℕ, weight n w) =ᶠ[𝓝 z]
      (fun w ↦ -2 * w * (Complex.digamma w - Complex.digamma (w + 1 / 2))) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    simpa only [weight_eq] using tsum_catalan_div_four_pow_mul_binom hw
  have hd := Complex.hasSum_deriv_of_summable_norm summable_catalan_coeff
    (F := weight) (U := {w : ℂ | 0 < w.re})
    (fun n w hw ↦ (weight_derivative n hw).differentiableAt.differentiableWithinAt)
    hopen (fun n w hw ↦ weight_norm_le n hw) hz
  rw [heq.deriv_eq, (closed_form_derivative hz).deriv] at hd
  have hd' := hd.congr_fun fun n ↦ (weight_derivative n hz).deriv.symm
  have hs := summable_catalan_coeff.of_norm_bounded (fun n ↦ weight_norm_le n hz)
  have hv := hs.hasSum
  have he : ∑' n : ℕ, weight n z =
      -2 * z * (Complex.digamma z - Complex.digamma (z + 1 / 2)) := by
    simpa only [weight_eq] using tsum_catalan_div_four_pow_mul_binom hz
  rw [he] at hv
  have hh := (hv.mul_right (Complex.digamma (z + 1) + Real.eulerMascheroniConstant)).sub hd'
  convert hh.tsum_eq using 1
  · apply tsum_congr
    intro n
    rw [weight_eq]
    ring
  · ring

end

end MetaMathlibExt
