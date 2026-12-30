/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GPYMaynardSieveReduction
public import MathlibExt.NumberTheory.PrimeGapBoundsHypothesesDefs
public import MathlibExt.NumberTheory.PrimeGapLiminf
import MathlibExt.NumberTheory.AdmissibleFinsetSmallPrimes
import MathlibExt.NumberTheory.MaynardSieve.Asymptotics
import MathlibExt.NumberTheory.MaynardVariationalBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Maynard's bound `lim inf (p_{n+1} - p_n) ≤ 12` under Elliott–Halberstam

Maynard's polynomial profile in five variables and the admissible set `{0, 2, 6, 8, 12}` give, under
the Elliott–Halberstam conjecture, infinitely many pairs of primes at distance at most `12`.

## Main results

* `infinite_one_lt_primeShiftCount_of_elliottHalberstam`: two primes among infinitely many
  translates of `{0, 2, 6, 8, 12}`.
* `WantedExt.NumberTheory.PrimeGapBounds.maynardElliottHalberstamUpperBound`:
  `lim inf (p_{n+1} - p_n) ≤ 12`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open MathlibExt.NumberTheory.GPYMaynard WantedExt.NumberTheory.Polymath8b
open WantedExt.NumberTheory.MaynardVariationalBounds

/-- **Maynard's polynomial profile in five variables is a Lipschitz profile.** -/
private theorem isLipschitzProfile_fiveProfile : IsLipschitzProfile 5 fiveProfile := by
  have hP : ContDiff ℝ 1 fun x : Fin 5 → ℝ => fivePolynomial (slack x) (sumSq x) := by
    unfold fivePolynomial slack sumSq
      MathlibExt.Probability.Statistics.HighDimensional.sqL2norm
    fun_prop
  convert isLipschitzProfile_of_contDiff hP using 2 with x
  simp only [fiveProfile, Set.indicator_apply, openSimplex,
    MathlibExt.Analysis.Convex.openCornerSimplex, Set.mem_ofPred_eq]

/-- **Two primes among infinitely many translates of `{0, 2, 6, 8, 12}`.** Under the
Elliott–Halberstam conjecture, for infinitely many natural numbers `n` at least two of `n`, `n + 2`,
`n + 6`, `n + 8`, `n + 12` are prime.

Source: [J. Maynard, *Small gaps between primes* (arXiv version 3, proof of Theorem
1.4)][maynard2013small]. -/
theorem infinite_one_lt_primeShiftCount_of_elliottHalberstam (hEH : ElliottHalberstam) :
    {n : ℕ | (1 : ℝ) < primeShiftCount {0, 2, 6, 8, 12} n}.Infinite := by
  refine infinite_lt_primeShiftCount_of_isLipschitzProfile (k := 5) (θ := 9999 / 10000) rfl ?_
    isLipschitzProfile_fiveProfile (by norm_num) (hEH _ (by norm_num) (by norm_num)) ?_
  · rw [MetaMathlibExt.isAdmissibleFinset_iff_bounded]
    decide
  · simp only [maynardI_fiveProfile, maynardJ_fiveProfile, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num

end MathlibExt.NumberTheory.MaynardSieve

namespace WantedExt.NumberTheory.PrimeGapBounds

open MathlibExt.NumberTheory MathlibExt.NumberTheory.GPYMaynard

/-- **Maynard's bound under Elliott–Halberstam.** Let $p_0 < p_1 < p_2 < \cdots$ be the primes in
increasing order. If the Elliott–Halberstam conjecture holds at every level $\theta$ with
$0 < \theta < 1$, in Polymath8b's dyadic form, then $\liminf_{n \to \infty} (p_{n+1} - p_n) \le 12$,
where the liminf is taken in $\mathbb{N} \cup \{\infty\}$.

Source: Maynard (2015); Polymath8b v4, Theorem 1.3(iii). -/
theorem maynardElliottHalberstamUpperBound :
  Polymath8b.ElliottHalberstam → primeGapLiminf ≤ (12 : WithTop ℕ) := by
  intro hEH
  have hfreq := frequently_nth_prime_add_sub_le_of_infinite {0, 2, 6, 8, 12} 1 12 (by decide)
    (by simpa only [Nat.cast_one] using
      MaynardSieve.infinite_one_lt_primeShiftCount_of_elliottHalberstam hEH)
  rw [show (12 : WithTop ℕ) = ((12 : ℕ) : WithTop ℕ) from rfl, primeGapLiminf_le_iff_infinite]
  exact Nat.frequently_atTop_iff_infinite.mp hfreq

end WantedExt.NumberTheory.PrimeGapBounds
