/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral
public import MathlibExt.Combinatorics.Enumerative.OddIndexGammaBinomial
public import MathlibExt.Combinatorics.Enumerative.WaringGammaBinomialSum
public import MathlibExt.Combinatorics.Enumerative.AlternatingBinomialPolynomial
public import MathlibExt.Combinatorics.Enumerative.AlternatingCentralBinomialConvolution
public import MathlibExt.Combinatorics.Enumerative.AlternatingGammaBinomialConvolution
public import MathlibExt.Combinatorics.Enumerative.AlternatingCentralBinomialSum
public import MathlibExt.Combinatorics.Enumerative.BinomialPolynomialRescale
public import MathlibExt.Combinatorics.Enumerative.AlternatingWeightedCentralBinomialSum
public import MathlibExt.Combinatorics.Enumerative.CatalanBernstein
public import MathlibExt.Combinatorics.Enumerative.CatalanShiftPolynomial
public import MathlibExt.Combinatorics.Enumerative.CentralBinomialBernstein
public import MathlibExt.Combinatorics.Enumerative.CosinePowerIntegral
public import MathlibExt.Combinatorics.Enumerative.KnuthAlternatingBinomialPowers
public import MathlibExt.Combinatorics.Enumerative.KnuthGammaBernstein
public import MathlibExt.Combinatorics.Enumerative.KnuthBinomialOrdinaryPowers
public import MathlibExt.Combinatorics.Enumerative.KnuthBinomialTransformEven
public import MathlibExt.Combinatorics.Enumerative.KnuthBinomialTransformOdd
public import MathlibExt.Combinatorics.Enumerative.KnuthGammaSimonsTwoParameter
public import MathlibExt.Combinatorics.Enumerative.OddCatalanBinomialSum
public import MathlibExt.Combinatorics.Enumerative.ParityWeightedBinomialSum
public import MathlibExt.Combinatorics.Enumerative.TouchardCatalanIdentity
public import MathlibExt.Combinatorics.KnuthEvenBinomialReciprocal
public import MathlibExt.Analysis.SpecialFunctions.HalfAngleCosineIntegral
public import MathlibExt.Combinatorics.KnuthOldSumBinomialQuotients
public import MathlibExt.Combinatorics.Enumerative.KnuthTwoParameterGammaBinomialTransform
public import MathlibExt.Combinatorics.Enumerative.TwoParameterBinomialPolynomial
public import MathlibExt.Combinatorics.Enumerative.KnuthReciprocalGammaBinomialTransform
public import MathlibExt.Combinatorics.Enumerative.KnuthBinomialTransformOddLeft
public import MathlibExt.Combinatorics.Enumerative.ShiftedCentralBinomialTransform
public import MathlibExt.Combinatorics.Enumerative.ReciprocalBinomialPolynomial

/-!
# One-parameter extension of Knuth's alternating binomial sum

* `MetaMathlibExt.sum_neg_one_pow_sub_choose_gammaBinom` evaluates the alternating
  sum as a sum over even binomial indices.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

section Helpers

private lemma cancel_pow_scale (a b c : ℂ) (k : ℕ) :
    a / 2 ^ k * b * c * 2 ^ k = a * b * c := by
  calc
    _ = (a / 2 ^ k * 2 ^ k) * b * c := by ac_rfl
    _ = _ := by rw [div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))]

end Helpers

/-- **One-parameter extension of the alternating sum of $\binom{n}{k} \binom{2k}{k}$.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\,\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex numbers $u$ and $w$. For every natural number $n$ and every real
number $v > -1$, the following identity holds in $\mathbb{C}$:
$$\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} \binom{2k+v}{(2k+v)/2} \binom{k+v}{v/2}^{-1}
= \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \binom{2k}{k} \binom{(2k+v)/2}{k}^{-1}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 18 (`integers-2026-A19-thm-18`). -/
public theorem sum_neg_one_pow_sub_choose_gammaBinom (n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        (-1) ^ (n - k) * (n.choose k : ℂ) * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom (k + v) (v / 2))⁻¹ =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) * (gammaBinom ((2 * k + v) / 2) k)⁻¹
    := by
  have h := knuth_poly_gammaBinom_mul_pow n v hv (-1)
  rw [show (1 : ℂ) - (-1) = 2 by norm_num] at h
  refine (sum_congr rfl fun k _ ↦ ?_).trans (h.trans (sum_congr rfl fun k _ ↦ ?_))
  · rw [cancel_pow_scale]
    ac_rfl
  · rw [cancel_pow_scale]

end

end MetaMathlibExt
