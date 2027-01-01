/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.WrightFisherChain
public import MathlibExt.Probability.FiniteProbability
import Mathlib.RingTheory.Polynomial.Bernstein

/-!
# Variance of a sample after one generation of neutral drift

A population of `M = 2N` gene copies makes one neutral Wright–Fisher step from `i` copies of an
allele, to `X ~ Bin(M, i/M)` copies; an observer then records `n` copies of the new generation
with replacement, `Y | X = j ~ Bin(n, j/M)`. The recorded frequency `Y/n` has variance
`p(1 - p)(1/M + (1 - 1/M)/n)` with `p = i/M`: the drift term `p(1 - p)/M` does not shrink as the
observer counts more copies.

## Main results

* `Domains.Biology.PopulationGenetics.DriftSampleVariance.variance_sample_after_drift`: the
  variance of the recorded frequency under the joint law of the drift step and the sample.

## Implementation notes

The joint law is the finite weight `(j, k) ↦ P(i, j) b_{n,k}(j/M)` on
`Fin (M + 1) × Fin (n + 1)`, the row of main's neutral Wright–Fisher matrix `wrightFisher M`
times Mathlib's Bernstein basis value `bernstein n k (j/M)`, the probability of `k` successes in
`n` draws with success probability `j/M`; the variance is main's finite-weight variance. The
conditional moments of the sample come from Mathlib's Bernstein identities, and the moments of
the drift step from main's count martingale and one-step decay of heterozygosity.

## References

* G. Coop, *Population and Quantitative Genetics* (notes, August 2020), §4.1, equations 4.1–4.2;
  Appendix A.2, equations A.22 and A.26–A.29 (not read; unverified)
-/

open Finset MathlibExt.Probability.FiniteProbability
open MathlibExt.Biology.PopulationGenetics.WrightFisherChain

public section

namespace Domains.Biology.PopulationGenetics.DriftSampleVariance

/-- **Variance of a sample after one generation of neutral drift.** Let $N, n \ge 1$ and
$M = 2N$, the number of gene copies of a diploid population of $N$ individuals at a biallelic
locus. Fix the initial count $i \in \{0, \ldots, M\}$ and put $p = i/M$. Let $X$ be the count after
one neutral Wright–Fisher step, $X \sim \mathrm{Bin}(M, p)$, and given $X = j$ let the observed
count be $Y \sim \mathrm{Bin}(n, j/M)$ ($n$ independent copies drawn with replacement). Under the
joint law of $(X, Y)$, which gives $(j, k)$ the weight
$\binom{M}{j} p^j (1-p)^{M-j} \binom{n}{k} (j/M)^k (1 - j/M)^{n-k}$,

$$\operatorname{Var}(Y/n) = p(1-p)\left[\frac{1}{M} + \frac{1 - 1/M}{n}\right].$$

Source: G. Coop, *Population and Quantitative Genetics* (notes, August 2020), §4.1, equations
4.1–4.2; Appendix A.2, equations A.22 and A.26–A.29, as background for the Wright–Fisher step and
the moment identities (not read; unverified).

The two-stage variance formula and its proof are derived here. -/
theorem variance_sample_after_drift {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (i : Fin (2 * N + 1)) :
    variance
        (fun jk : Fin (2 * N + 1) × Fin (n + 1) =>
          (wrightFisher (2 * N)).prob i jk.1 * bernstein n jk.2 (bernstein.z jk.1))
        (fun jk => ((jk.2 : ℕ) : ℝ) / n) =
      ((i : ℕ) : ℝ) / (2 * N) * (1 - ((i : ℕ) : ℝ) / (2 * N)) *
        (1 / (2 * N) + (1 - 1 / (2 * N)) / n) := by
  have hMR : ((2 * N : ℕ) : ℝ) = 2 * N := by push_cast; ring
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  -- Moments of the sample given the drifted count: total mass, mean and second moment.
  have hb (k : ℕ) (q : unitInterval) : bernstein n k q = (bernsteinPolynomial ℝ n k).eval (q : ℝ) :=
    rfl
  have hmean (q : unitInterval) :
      ∑ k : Fin (n + 1), bernstein n k q * (((k : ℕ) : ℝ) / n) = q := by
    have h := congrArg (Polynomial.eval (q : ℝ)) (bernsteinPolynomial.sum_smul ℝ n)
    simp only [nsmul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_natCast, Polynomial.eval_X] at h
    rw [Finset.sum_range (fun k => (k : ℝ) * (bernsteinPolynomial ℝ n k).eval (q : ℝ))] at h
    simp only [hb, mul_div_assoc', ← Finset.sum_div]
    rw [div_eq_iff hnR]
    simpa [mul_comm] using h
  have hsq (q : unitInterval) :
      ∑ k : Fin (n + 1), bernstein n k q * (((k : ℕ) : ℝ) / n) ^ 2 =
        (q : ℝ) * (1 - q) / n + (q : ℝ) ^ 2 := by
    have hv := bernstein.variance hn.ne' q
    have hterm (k : Fin (n + 1)) : bernstein n k q * (((k : ℕ) : ℝ) / n) ^ 2 =
        ((q : ℝ) - (bernstein.z k : ℝ)) ^ 2 * bernstein n k q - (q : ℝ) ^ 2 * bernstein n k q +
          2 * q * (bernstein n k q * (((k : ℕ) : ℝ) / n)) := by
      change _ = ((q : ℝ) - ((k : ℕ) : ℝ) / n) ^ 2 * _ - _ + _
      ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hv,
      bernstein.probability, hmean]
    ring
  -- Moments of the drifted frequency `j / M`.
  have hz (j : Fin (2 * N + 1)) : (bernstein.z j : ℝ) = ((j : ℕ) : ℝ) / (2 * N : ℕ) :=
    coe_z (2 * N) j
  have hrow : ∑ j, (wrightFisher (2 * N)).prob i j = 1 := (wrightFisher (2 * N)).row_sum i
  have hdrift1 : ∑ j, (wrightFisher (2 * N)).prob i j * (bernstein.z j : ℝ) = bernstein.z i := by
    simp only [hz, mul_div_assoc', ← Finset.sum_div, sum_prob_mul_wrightFisher]
  have hdrift2 :
      ∑ j, (wrightFisher (2 * N)).prob i j * ((bernstein.z j : ℝ) * (1 - bernstein.z j)) =
        (1 - 1 / ((2 * N : ℕ) : ℝ)) * ((bernstein.z i : ℝ) * (1 - bernstein.z i)) := by
    have h := sum_prob_mul_heterozygosity (2 * N) i
    simp only [heterozygosity] at h
    have h2 : ∑ j, (wrightFisher (2 * N)).prob i j * ((bernstein.z j : ℝ) * (1 - bernstein.z j)) =
        (1 / 2) * ∑ j, (wrightFisher (2 * N)).prob i j *
          (2 * (bernstein.z j : ℝ) * (1 - bernstein.z j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, h]
    ring
  -- The joint weight is a probability weight; the two moments of `Y / n`.
  set w : Fin (2 * N + 1) × Fin (n + 1) → ℝ := fun jk =>
    (wrightFisher (2 * N)).prob i jk.1 * bernstein n jk.2 (bernstein.z jk.1) with hw
  have hw1 : ∑ jk, w jk = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hw, ← Finset.mul_sum, bernstein.probability, mul_one, hrow]
  have hE1 : expectation w (fun jk => ((jk.2 : ℕ) : ℝ) / n) = bernstein.z i := by
    rw [expectation, Fintype.sum_prod_type]
    simp only [hw, mul_assoc, ← Finset.mul_sum, hmean, hdrift1]
  have hE2 : expectation w (fun jk => (((jk.2 : ℕ) : ℝ) / n) ^ 2) =
      (1 - 1 / ((2 * N : ℕ) : ℝ)) * ((bernstein.z i : ℝ) * (1 - bernstein.z i)) / n +
        ((bernstein.z i : ℝ) -
          (1 - 1 / ((2 * N : ℕ) : ℝ)) * ((bernstein.z i : ℝ) * (1 - bernstein.z i))) := by
    rw [expectation, Fintype.sum_prod_type]
    simp only [hw, mul_assoc, ← Finset.mul_sum, hsq]
    have hsplit (j : Fin (2 * N + 1)) : (wrightFisher (2 * N)).prob i j *
        ((bernstein.z j : ℝ) * (1 - bernstein.z j) / n + (bernstein.z j : ℝ) ^ 2) =
          1 / n * ((wrightFisher (2 * N)).prob i j * ((bernstein.z j : ℝ) * (1 - bernstein.z j))) +
            ((wrightFisher (2 * N)).prob i j * (bernstein.z j : ℝ) -
              (wrightFisher (2 * N)).prob i j * ((bernstein.z j : ℝ) * (1 - bernstein.z j))) := by
      ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdrift1,
      hdrift2]
    ring
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [variance_eq_sub hw1, hE1, hE2, hz i, hMR]
  field_simp
  ring

end Domains.Biology.PopulationGenetics.DriftSampleVariance
