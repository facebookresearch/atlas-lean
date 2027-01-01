/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.CoalescentFStatistics
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Locus-averaged $F_{ST}$ as the spectrum of the between-population genotype matrix

This module states, as a target, that for a sample of haploid genotypes from `K ≥ 2`
populations the locus average of Wright's `F_ST` equals the sum of the leading `K - 1` eigenvalues
of the scaled between-population genotype matrix, divided by the number of loci, and half the
locus average of Nei's `D_ST` equals the same sum for the unscaled matrix; equivalently, both are
given by the within-population matrix.

## References

* [O. François and C. Gain, *A spectral theory for Wright's inbreeding coefficients and related
  quantities*][francois2021spectral] (not read; unverified)
-/

@[expose] public section

open Matrix
open MathlibExt.Biology.PopulationGenetics.FStatistics (meanFreq hetSub hetTotal)
open MathlibExt.Biology.PopulationGenetics.CoalescentFStatistics (centered)

namespace WantedExt.Biology.SpectralFSTWanted

/-- **Locus-averaged $F_{ST}$ as the spectrum of the between-population genotype matrix.** A
haploid sample of $n$ individuals is genotyped at $L$ biallelic loci, $x_{i\ell} \in \{0, 1\}$
counting the derived alleles of individual $i$ at locus $\ell$. Each individual belongs to one of
$K \ge 2$ predefined populations, given by a map $\mathrm{pop}$ onto the $K$ populations, so that
population $k$ has $n_k \ge 1$ members, sample fraction $c_k = n_k / n$ and derived-allele
frequency $p_{k\ell}$, the mean of $x_{i\ell}$ over its members, at locus $\ell$. The pooled
frequency is $P_\ell = \sum_k c_k p_{k\ell}$, the mean frequency of the populations weighted by
$c$ (`meanFreq`). At each locus, with the within-population and total heterozygosities
$H_S = 2 \sum_k c_k p_k (1 - p_k)$ (`hetSub`) and $H_T = 2 P (1 - P)$ (`hetTotal`), set
$D_{ST} = H_T - H_S$ and $F_{ST} = D_{ST} / H_T$, and write $E[Q] = \frac1L \sum_\ell Q_\ell$ for
the average over loci.

The column-centered genotype matrix $Z$ (`centered`) has entries $z_{i\ell} = x_{i\ell} - P_\ell$.
For $i$ in population $k$ write $z_{i\ell} = z^{ST}_{i\ell} + z^S_{i\ell}$, with
$z^{ST}_{i\ell} = p_{k\ell} - P_\ell$, the entries of the between-population matrix $Z^{ST}$, and
$z^S_{i\ell} = x_{i\ell} - p_{k\ell}$, those of the within-population matrix $Z^S$. The scaled
matrices $Z^{ST,sc}$ and $Z^{S,sc}$ divide column $\ell$ by $\sqrt{P_\ell (1 - P_\ell)}$. For a
matrix $M$ with $n$ rows, $\sigma_1^2(M) \ge \sigma_2^2(M) \ge \cdots$ are the eigenvalues of
$M M^{\top} / n$, the squared singular values of $M$ divided by $n$, in decreasing order, written
$\rho_k^2$ for a scaled matrix. Then, first, $z^{ST}_{i\ell} = \sum_{j \ne k} c_j (p_{k\ell} -
p_{j\ell})$ for $i$ in population $k$, $Z = Z^{ST} + Z^S$, and $Z^{ST}$ has rank at most $K - 1$.
Second (Theorem 1), $E[F_{ST}] = \frac1L \sum_{k=1}^{K-1} \rho_k^2(Z^{ST,sc})$ and
$E[D_{ST}] / 2 = \frac1L \sum_{k=1}^{K-1} \sigma_k^2(Z^{ST})$. Third (Corollary),
$\|Z\|^2 = \|Z^{ST}\|^2 + \|Z^S\|^2$ for the Hilbert–Schmidt norm, the sum of the squared
entries, and $E[F_{ST}] = 1 - \frac1L \sum_{j=1}^{n-K} \rho_j^2(Z^{S,sc})$ and
$E[D_{ST}] = E[H_T] - \frac2L \sum_{j=1}^{n-K} \sigma_j^2(Z^S)$.

The page's frequencies $p_{k\ell}$ presuppose that every population has a member, its average
$E[Q] = \frac1L \sum_\ell Q_\ell$ that there is at least one locus, and its divisions by $H_T$ and
by $\sqrt{P_\ell (1 - P_\ell)}$ that every locus is polymorphic in the sample, $0 < P_\ell < 1$;
stating these as hypotheses is introduced here, as is taking the eigenvalues of $M M^{\top} / n$ as
those of $M M^{\top}$ divided by $n$, which the page's parenthesis describes them as. The page
assumes $K \ge 2$; the identities also hold for $K = 1$, where $Z^{ST} = 0$, so the hypothesis is
kept without being needed.

Source: as stated on the repository page *Locus-averaged $F_{ST}$ as the spectrum of the
between-population genotype matrix*
(`locus-averaged-fst-as-the-spectrum-of-the-between-population-matrix.md` in
`spectral-theory-of-wright-s-fst` under
`graph/roadmap/Biology/population-structure/wright-s-f-statistics`), which credits
[O. François and C. Gain, *A spectral theory for Wright's inbreeding coefficients and related
quantities* (Theorem 1, Corollary, Eqs. (1)–(7) and Methods)][francois2021spectral]
(not read; unverified). -/
public theorem_wanted locusAveraged_fst_eq_spectrum {n K L : ℕ} (_hK : 2 ≤ K) (hL : 0 < L)
    (x : Fin n → Fin L → ℝ) (hx : ∀ i ℓ, x i ℓ = 0 ∨ x i ℓ = 1)
    (pop : Fin n → Fin K) (hpop : Function.Surjective pop) :
    let c : Fin K → ℝ := fun k => ((Finset.univ.filter fun i => pop i = k).card : ℝ) / n
    let p : Fin K → Fin L → ℝ := fun k ℓ =>
      (∑ i ∈ Finset.univ.filter (fun i => pop i = k), x i ℓ) /
        ((Finset.univ.filter fun i => pop i = k).card : ℝ)
    let P : Fin L → ℝ := fun ℓ => meanFreq c fun k => p k ℓ
    let HT : Fin L → ℝ := fun ℓ => hetTotal c fun k => p k ℓ
    let DST : Fin L → ℝ := fun ℓ => hetTotal c (fun k => p k ℓ) - hetSub c fun k => p k ℓ
    let FST : Fin L → ℝ := fun ℓ => DST ℓ / HT ℓ
    let E : (Fin L → ℝ) → ℝ := fun Q => (∑ ℓ, Q ℓ) / L
    let Z : Matrix (Fin n) (Fin L) ℝ := Matrix.of (centered x)
    let ZST : Matrix (Fin n) (Fin L) ℝ := Matrix.of fun i ℓ => p (pop i) ℓ - P ℓ
    let ZS : Matrix (Fin n) (Fin L) ℝ := Matrix.of fun i ℓ => x i ℓ - p (pop i) ℓ
    let scaled : Matrix (Fin n) (Fin L) ℝ → Matrix (Fin n) (Fin L) ℝ :=
      fun M => Matrix.of fun i ℓ => M i ℓ / Real.sqrt (P ℓ * (1 - P ℓ))
    let topEigenSum : ℕ → Matrix (Fin n) (Fin L) ℝ → ℝ := fun r M =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin n)) => k.val < r),
        ((isHermitian_mul_conjTranspose_self M).eigenvalues₀ k / n)
    (∀ ℓ, 0 < P ℓ ∧ P ℓ < 1) →
      ((∀ i ℓ, ZST i ℓ = ∑ j ∈ Finset.univ.filter (· ≠ pop i), c j * (p (pop i) ℓ - p j ℓ)) ∧
        Z = ZST + ZS ∧ ZST.rank ≤ K - 1) ∧
      (E FST = topEigenSum (K - 1) (scaled ZST) / L ∧ E DST / 2 = topEigenSum (K - 1) ZST / L) ∧
      (((∑ i, ∑ ℓ, Z i ℓ ^ 2) = (∑ i, ∑ ℓ, ZST i ℓ ^ 2) + ∑ i, ∑ ℓ, ZS i ℓ ^ 2) ∧
        E FST = 1 - topEigenSum (n - K) (scaled ZS) / L ∧
        E DST = E HT - 2 * topEigenSum (n - K) ZS / L)

end WantedExt.Biology.SpectralFSTWanted
