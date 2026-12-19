/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Poisson.Basic
public import CSLibExt.MachineLearning.KMeans
public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.Statistics.ExactTests.TailPValue
public import Domains.Biology.Omics.HierarchicalCountMLEVarying

import MathlibExt.Probability.Distributions.PoissonGamma

/-!
# The Poisson excess-mutation test for driver regulatory elements

D'Antonio et al. (2017) test candidate regulatory elements, DNase I hypersensitive sites (DHSs),
for an excess of somatic point mutations over the local neutral expectation. The elements are
first clustered, separately on each chromosome, by `k`-means on five standardized covariates of
local mutation rate: replication timing, open or closed chromatin status, GC content, local gene
density, and the trinucleotide-content expectation

  `μᵢ = ∑ₜ n_{i,t} M_t / N_t`                                                         (1)

of element `i`, where `n_{i,t}` counts the occurrences of the trinucleotide `t` in the element,
and `M_t` and `N_t` count the mutations at `t` and the occurrences of `t` in the genome
(centromeric regions excluded). Within a cluster the per-nucleotide neutral mutation probability
`μ` is taken to be constant, so that an element of repeat-masked length `L` carries
`n ~ Po(μ L)` mutations under neutrality. The rate is estimated from the `N` elements of the
cluster,

  `μ̂ = (∑ᵢ nᵢ) / (∑ᵢ Lᵢ)`,                                                          (2)

and an element with `n` mutations gets the upper Poisson tail

  `p = 1 - ∑_{k < n} λ̂^k / k! e^{-λ̂}`, `λ̂ = μ̂ L`.                                (3)

As `n` is discrete, the null distribution of `p` is not uniform; the source obtains it by
simulating counts `nᵢ ~ Po(μ̂ᵢ Lᵢ)` for every element. With `F_exp` and `F_obs` the
distribution functions of the simulated and of the observed `p` values, the false discovery rate
at the threshold `p*` is estimated by

  `FDR(p*) = F_exp(p*) / F_obs(p*)`.                                                 (4)

## Conventions

* The elements form a finite type `ι`, on chromosomes `chrom i : C`, the trinucleotides a finite
  type `τ` (the 64 from `AAA` to `TTT` in the source), and the simulation replicates a finite
  type `ρ` (100 in the source). Lengths `L` (base pairs left after repeat masking), mutation
  counts `n` and simulated counts are natural numbers.
* A covariate is standardized over all the elements
  (`MathlibExt.Probability.FiniteProbability.standardize`: mean `0`, standard deviation with
  divisor `card ι`), and the five form a vector of `EuclideanSpace ℝ (Fin 5)`.
* The clustering (`ChromosomeKMeans`) splits the elements of each chromosome into clusters, each
  holding an element, such that every element is nearest to the centroid of its own cluster
  among the centroids of its chromosome's clusters (`Cslib.MachineLearning.KMeans.Nearest`): the
  assignment at which Lloyd's algorithm stops. Its start and the number of clusters are not fixed
  by the source, and the clustering need not be unique. A cluster is labelled by its chromosome
  and its index there, so that clusters on different chromosomes are distinct.
* The general calculation (`clusterRate`, `pValue`, `observedCDF`, `simulatedCDF`,
  `expectedCDF`) takes any labelling `cluster : ι → κ` of the elements.
* The rate of a cluster is `MathlibExt.Biology.Omics.HierarchicalCount.pooledMean` of its
  elements, which is `0` when their total length is `0`.
* `p` is `MathlibExt.Probability.Statistics.ExactTests.upperTail` of Mathlib's
  `poissonMeasure λ̂`, the probability that a `Po(λ̂)` count is at least `n`; `pValue_eq` is (3).
* The simulated counts are an input `sim : ρ → ι → ℕ`. Each simulated count is scored by (3) at
  its element's fitted mean `λ̂ᵢ`, as the observed count is, and `F_exp(p*)` (`simulatedCDF`) is
  the fraction of the simulated `p` values at most `p*`. `expectedCDF` is the exact null
  distribution function that it estimates: its expectation when there is at least one replicate
  and each simulated count has its element's fitted Poisson law `Po(λ̂ᵢ)`
  (`integral_simulatedCDF`). `F_obs(p*)` is the fraction of elements whose `p` is at most `p*`.
* The false discovery rate estimate (`fdrEstimate`) is `0` where `F_obs(p*) = 0`, by
  `x / 0 = 0`. It is a ratio of distribution functions, not a probability, and can exceed `1`.

## Main definitions

* `trinucleotideExpectation`: the covariate (1); `covariates`: the standardized covariate vector.
* `ChromosomeKMeans`: a `k`-means clustering on each chromosome; `ChromosomeKMeans.cluster`: the
  cluster of an element.
* `clusterRate`: the rate estimate (2) of a cluster; `fittedMean`: the fitted mean `λ̂ = μ̂ L`.
* `pValue`: the test statistic (3).
* `observedCDF`, `simulatedCDF`: `F_obs` and `F_exp`; `expectedCDF`: the exact null
  distribution function.
* `fdrEstimate`: the test's false discovery rate estimate (4), from the chromosomes, the
  covariates, a `k`-means clustering on each chromosome, the lengths, the counts and the
  simulated counts.

## Main results

* `clusterRate_eq`: (2) as a sum over the elements of the cluster.
* `pValue_eq`: (3).
* `upperTail_le_pValue`: if the estimate `μ̂` is at least a rate `μ`, the `p` value at `μ` is at
  most `p`: when the fitted rate overestimates the neutral rate, the reported `p` value is
  conservative.
* `integral_simulatedCDF`: when there is at least one replicate and each simulated count has its
  element's fitted Poisson law, the simulated distribution function has expectation
  `expectedCDF`.
* `expectedCDF_le`: `F(p*) ≤ p*` on `[0, 1]` for the exact null distribution function: the null
  `p` values are super-uniform, so the uniform distribution function only bounds it from above.
* `observedCDF_mono`, `simulatedCDF_mono`, `expectedCDF_mono`, `fdrEstimate_nonneg`.

## References

* M. D'Antonio, D. Weghorn, A. D'Antonio-Chronowska, F. Coulet, K. M. Olson, C. DeBoever et al.,
  "Identifying DNase I hypersensitive sites as driver distal regulatory elements in breast
  cancer", Nat. Commun. 8 (2017), 436, <https://doi.org/10.1038/s41467-017-00100-x>: Methods
  ("Clustering DHSs into groups of similar sequence characteristics", "Inference of mutation
  probability", "Test statistic p", "False discovery rate"), eqs. (1)–(4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open MathlibExt.Biology.Omics.HierarchicalCount (pooledMean)
open MathlibExt.Probability.Statistics.ExactTests (upperTail isValidPValue_upperTailPValue)
open MathlibExt.Probability.FiniteProbability (standardize)
open Cslib.MachineLearning.KMeans (Nearest centers)
open scoped NNReal Nat

namespace Domains.Biology.CancerGenomics.PoissonExcessMutation

variable {ι κ τ ρ C : Type*}

/-! ### Covariates and clustering -/

section Covariates

variable [Fintype τ]

/-- The trinucleotide-content expectation of element `i` (D'Antonio et al. 2017, eq. (1)):

  `μᵢ = ∑ₜ n_{i,t} M_t / N_t`,

where `occ i t = n_{i,t}` is the number of occurrences of the trinucleotide `t` in element `i`,
`M t` the number of mutations observed at `t` and `N t` the number of occurrences of `t` in the
genome, both counted with the centromeric regions excluded in the source. It is the
context-dependent mutation expectation of the element up to a constant factor, and the fifth
covariate of local mutation rate on which the elements are clustered. A trinucleotide absent from
the genome (`N t = 0`) contributes `0`, by `x / 0 = 0`. -/
noncomputable def trinucleotideExpectation (occ : ι → τ → ℕ) (M N : τ → ℕ) (i : ι) : ℝ :=
  ∑ t, (occ i t : ℝ) * (M t : ℝ) / (N t : ℝ)

/-- The trinucleotide-content expectation is nonnegative. -/
theorem trinucleotideExpectation_nonneg (occ : ι → τ → ℕ) (M N : τ → ℕ) (i : ι) :
    0 ≤ trinucleotideExpectation occ M N i := by
  unfold trinucleotideExpectation
  positivity

variable [Fintype ι]

/-- The five standardized covariates of local mutation rate of element `i`, on which the
elements are clustered (D'Antonio et al. 2017): in this order, replication timing, open or closed
chromatin status, GC content, local gene density and the trinucleotide-content expectation
`trinucleotideExpectation occ M N` (eq. (1)), each standardized over the elements
(`MathlibExt.Probability.FiniteProbability.standardize`), as a vector of the Euclidean space
`ℝ⁵` in which `k`-means measures distances. The first four are given as real values per
element. -/
noncomputable def covariates (replicationTiming chromatin gcContent geneDensity : ι → ℝ)
    (occ : ι → τ → ℕ) (M N : τ → ℕ) (i : ι) : EuclideanSpace ℝ (Fin 5) :=
  !₂[standardize replicationTiming i, standardize chromatin i, standardize gcContent i,
    standardize geneDensity i, standardize (trinucleotideExpectation occ M N) i]

end Covariates

section KMeans

variable [Fintype ι] [DecidableEq C]

/-- A `k`-means clustering of the elements of each chromosome on their covariate vectors, as
D'Antonio et al. (2017) cluster the elements before the test. The elements `i` on chromosome `c`
(`chrom i = c`) are split into `k c` clusters, each holding an element, and every element is at
least as close, in the Euclidean norm of `ℝ⁵`, to the centroid of its own cluster as to the
centroid of any other cluster of its chromosome (`Cslib.MachineLearning.KMeans.Nearest`, with the
centroids `Cslib.MachineLearning.KMeans.centers`). This is the assignment at which a run of
Lloyd's algorithm stops: when a run repeats its assignment, that assignment is nearest to the
centroids it gives. The start of the run and the number of clusters, which the source does not
fix, are free, and different runs may stop at different clusterings. -/
structure ChromosomeKMeans (chrom : ι → C) (x : ι → EuclideanSpace ℝ (Fin 5)) where
  /-- The number of clusters on chromosome `c`. -/
  k : C → ℕ
  /-- The cluster, among those of chromosome `c`, of each element on `c`. -/
  assign : (c : C) → {i // chrom i = c} → Fin (k c)
  /-- Every cluster holds an element. -/
  nonempty : ∀ c j, ∃ i, assign c i = j
  /-- Every element is nearest to the centroid of its own cluster among the centroids of the
  clusters of its chromosome. -/
  nearest : ∀ c, Nearest (fun i : {i // chrom i = c} => x i)
    (centers (fun i : {i // chrom i = c} => x i) (assign c)) (assign c)

/-- The cluster of element `i` in a `k`-means clustering on each chromosome: its chromosome and
its cluster there, so that clusters on different chromosomes are distinct. -/
def ChromosomeKMeans.cluster {chrom : ι → C} {x : ι → EuclideanSpace ℝ (Fin 5)}
    (K : ChromosomeKMeans chrom x) (i : ι) : Σ c : C, Fin (K.k c) :=
  ⟨chrom i, K.assign (chrom i) ⟨i, rfl⟩⟩

end KMeans

/-! ### The test -/

section Test

variable [Fintype ι] [DecidableEq κ]

/-- The estimated per-nucleotide neutral mutation probability of the cluster `c`
(D'Antonio et al. 2017, eq. (2)):

  `μ̂ = (∑ᵢ nᵢ) / (∑ᵢ Lᵢ)`,

the sums running over the elements `i` with `cluster i = c`, of repeat-masked lengths `L i` and
mutation counts `n i`: the pooled Poisson rate `pooledMean` of the cluster's elements, with the
lengths as size factors (`clusterRate_eq`). For positive lengths it is the maximum-likelihood
estimate of `μ` in the model `nᵢ ~ Po(μ Lᵢ)`; it is `0` when the cluster's total length is `0`.
It is a fitted Poisson rate, which for arbitrary counts can exceed `1`. It pools every element of
the cluster, including any under selection. -/
noncomputable def clusterRate (cluster : ι → κ) (L n : ι → ℕ) (c : κ) : ℝ :=
  pooledMean (fun i : {i // cluster i = c} => (L i : ℝ)) fun i => n i

/-- The fitted neutral mean `λ̂ = μ̂ L` of the mutation count of element `i`, with `μ̂` the rate
`clusterRate` of its cluster and `L` its repeat-masked length, as an element of `ℝ≥0`
(`coe_fittedMean`). -/
noncomputable def fittedMean (cluster : ι → κ) (L n : ι → ℕ) (i : ι) : ℝ≥0 :=
  (clusterRate cluster L n (cluster i) * L i).toNNReal

/-- The test statistic of element `i` (D'Antonio et al. 2017, eq. (3)): the probability that a
`Po(λ̂)` count is at least the observed count `n i`, where `λ̂ = μ̂ L` is the fitted mean
`fittedMean` of the element,

  `p = 1 - ∑_{k < n} λ̂^k / k! e^{-λ̂}` (`pValue_eq`).

It is the exact upper-tail `p` value of the count under the fitted neutral Poisson law. -/
noncomputable def pValue (cluster : ι → κ) (L n : ι → ℕ) (i : ι) : ℝ :=
  upperTail (poissonMeasure (fittedMean cluster L n i)) (n i)

/-- The distribution function `F_obs(t)` of the observed `p` values: the fraction of the elements
`i` whose `p` value `pValue cluster L n i` is at most `t` (`0` when there are no elements). -/
noncomputable def observedCDF (cluster : ι → κ) (L n : ι → ℕ) (t : ℝ) : ℝ :=
  (#{i | pValue cluster L n i ≤ t} : ℝ) / Fintype.card ι

/-- The distribution function `F_exp(t)` of the simulated `p` values (D'Antonio et al. 2017,
"Test statistic p"): given simulated counts `sim r i` for the replicates `r : ρ` (100 per element
in the source), drawn from the fitted neutral laws `Po(λ̂ᵢ)`, the fraction of the
`card ρ * card ι` simulated `p` values `upperTail (Po(λ̂ᵢ)) (sim r i)` that are at most `t`. Each
simulated count is scored at its element's fitted mean `λ̂ᵢ` (`fittedMean`), as the observed
count is in `pValue`. It is `0` when there are no replicates or no elements. When there is at
least one replicate and each simulated count has its element's fitted Poisson law `Po(λ̂ᵢ)`, its
expectation is `expectedCDF` (`integral_simulatedCDF`). -/
noncomputable def simulatedCDF [Fintype ρ] (cluster : ι → κ) (L n : ι → ℕ) (sim : ρ → ι → ℕ)
    (t : ℝ) : ℝ :=
  (#{x : ρ × ι | upperTail (poissonMeasure (fittedMean cluster L n x.2)) (sim x.1 x.2) ≤ t} : ℝ) /
    (Fintype.card ρ * Fintype.card ι)

/-- The exact null distribution function of the `p` values, which the simulated one
`simulatedCDF` estimates: the average over the elements `i` of the probability that a count
`K ~ Po(λ̂ᵢ)`, drawn from the element's fitted neutral law (`fittedMean`), has `p` value
`upperTail (Po(λ̂ᵢ)) K`, scored with the same `λ̂ᵢ` as in `pValue`, at most `t`. It is `0` when
there are no elements. -/
noncomputable def expectedCDF (cluster : ι → κ) (L n : ι → ℕ) (t : ℝ) : ℝ :=
  (∑ i, (poissonMeasure (fittedMean cluster L n i)).real
    {k | upperTail (poissonMeasure (fittedMean cluster L n i)) k ≤ t}) / Fintype.card ι

/-- **The Poisson excess-mutation test** of D'Antonio et al. (2017), through its estimate of the
false discovery rate at the threshold `t = p*` (eq. (4)):

  `FDR(p*) = F_exp(p*) / F_obs(p*)`.

The elements `i`, on the chromosomes `chrom i`, are clustered by `K`, a `k`-means clustering of
the elements of each chromosome on their five standardized covariates of local mutation rate
(`covariates`: replication timing, chromatin status, GC content, gene density and the
trinucleotide-content expectation `μᵢ = ∑ₜ n_{i,t} M_t / N_t` of eq. (1), from `occ`, `M` and
`N`); clusters on different chromosomes are distinct (`ChromosomeKMeans.cluster`). Within each
cluster the neutral mutation probability is estimated by `μ̂ = (∑ᵢ nᵢ) / (∑ᵢ Lᵢ)`
(`clusterRate`, eq. (2)), and element `i`, of length `L i` with `n i` mutations, gets the upper
Poisson tail `p = 1 - ∑_{k < n} λ̂^k / k! e^{-λ̂}` at `λ̂ = μ̂ L` (`pValue`, eq. (3)). `F_obs` is
the distribution function of these `p` values (`observedCDF`), and `F_exp` that of the `p` values
of the simulated counts `sim r i`, drawn from `Po(μ̂ᵢ Lᵢ)` and scored the same way
(`simulatedCDF`). The rate of a cluster of total length `0` is `0`, and the estimate is `0` where
`F_obs(p*) = 0`, by `x / 0 = 0`. It is a ratio of distribution functions, not a probability, and
can exceed `1`. -/
noncomputable def fdrEstimate [Fintype τ] [Fintype ρ] [DecidableEq C] (chrom : ι → C)
    (replicationTiming chromatin gcContent geneDensity : ι → ℝ) (occ : ι → τ → ℕ)
    (M N : τ → ℕ)
    (K : ChromosomeKMeans chrom
      (covariates replicationTiming chromatin gcContent geneDensity occ M N))
    (L n : ι → ℕ) (sim : ρ → ι → ℕ) (t : ℝ) : ℝ :=
  simulatedCDF K.cluster L n sim t / observedCDF K.cluster L n t

variable {cluster : ι → κ} {L n : ι → ℕ}

/-- The rate of a cluster is the total mutation count of its elements divided by their total
length (eq. (2)). -/
theorem clusterRate_eq (cluster : ι → κ) (L n : ι → ℕ) (c : κ) :
    clusterRate cluster L n c =
      (∑ i with cluster i = c, (n i : ℝ)) / ∑ i with cluster i = c, (L i : ℝ) := by
  rw [clusterRate, pooledMean,
    Finset.sum_subtype (p := fun i => cluster i = c) (univ.filter fun i => cluster i = c)
      (by simp) fun i => (n i : ℝ),
    Finset.sum_subtype (p := fun i => cluster i = c) (univ.filter fun i => cluster i = c)
      (by simp) fun i => (L i : ℝ)]

/-- The rate estimate is nonnegative. -/
theorem clusterRate_nonneg (cluster : ι → κ) (L n : ι → ℕ) (c : κ) :
    0 ≤ clusterRate cluster L n c := by
  rw [clusterRate_eq]
  positivity

/-- The fitted mean is `μ̂ L`. -/
theorem coe_fittedMean (cluster : ι → κ) (L n : ι → ℕ) (i : ι) :
    (fittedMean cluster L n i : ℝ) = clusterRate cluster L n (cluster i) * L i :=
  Real.coe_toNNReal _ (mul_nonneg (clusterRate_nonneg _ _ _ _) (Nat.cast_nonneg _))

/-- The test statistic is eq. (3) of D'Antonio et al. (2017):
`p = 1 - ∑_{k < n} λ̂^k / k! e^{-λ̂}` with `λ̂ = μ̂ L`. -/
theorem pValue_eq (cluster : ι → κ) (L n : ι → ℕ) (i : ι) :
    pValue cluster L n i =
      1 - ∑ k ∈ range (n i), (clusterRate cluster L n (cluster i) * L i) ^ k / (k ! : ℝ) *
        exp (-(clusterRate cluster L n (cluster i) * L i)) := by
  change (poissonMeasure _).real (Set.Ici (n i)) = _
  rw [poissonMeasure_real_Ici, coe_fittedMean]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The `p` value lies in `[0, 1]`. -/
theorem pValue_mem_Icc (cluster : ι → κ) (L n : ι → ℕ) (i : ι) :
    pValue cluster L n i ∈ Set.Icc 0 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- **When the fitted rate overestimates the neutral rate, the `p` value is conservative.** For
a per-nucleotide rate `μ` at most the estimate `μ̂` of the cluster of element `i`, the `p` value
of the element's count at the mean `μ L` is at most the reported `p` value at `λ̂ = μ̂ L`. The
source argues that elements under selection bias `μ̂` upwards from the neutral rate; on given
counts, though, `μ̂` can fall below it, and then the hypothesis fails. -/
theorem upperTail_le_pValue {i : ι} {μ : ℝ≥0}
    (hμ : (μ : ℝ) ≤ clusterRate cluster L n (cluster i)) :
    upperTail (poissonMeasure (μ * L i)) (n i) ≤ pValue cluster L n i := by
  have h : μ * (L i : ℝ≥0) ≤ fittedMean cluster L n i := by
    rw [← NNReal.coe_le_coe, coe_fittedMean, NNReal.coe_mul, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg _)
  exact poissonMeasure_real_Ici_mono (n i) h

/-- `F_obs` is nonnegative. -/
theorem observedCDF_nonneg (cluster : ι → κ) (L n : ι → ℕ) (t : ℝ) :
    0 ≤ observedCDF cluster L n t := by
  unfold observedCDF
  positivity

/-- `F_obs` is monotone. -/
theorem observedCDF_mono (cluster : ι → κ) (L n : ι → ℕ) :
    Monotone (observedCDF cluster L n) := by
  intro s t hst
  unfold observedCDF
  gcongr with i

/-- The simulated distribution function is nonnegative. -/
theorem simulatedCDF_nonneg [Fintype ρ] (cluster : ι → κ) (L n : ι → ℕ) (sim : ρ → ι → ℕ)
    (t : ℝ) : 0 ≤ simulatedCDF cluster L n sim t := by
  unfold simulatedCDF
  positivity

/-- The simulated distribution function is monotone. -/
theorem simulatedCDF_mono [Fintype ρ] (cluster : ι → κ) (L n : ι → ℕ) (sim : ρ → ι → ℕ) :
    Monotone (simulatedCDF cluster L n sim) := by
  intro s t hst
  unfold simulatedCDF
  gcongr with x

/-- The exact null distribution function is nonnegative. -/
theorem expectedCDF_nonneg (cluster : ι → κ) (L n : ι → ℕ) (t : ℝ) :
    0 ≤ expectedCDF cluster L n t := by
  unfold expectedCDF
  exact div_nonneg (Finset.sum_nonneg fun _ _ => measureReal_nonneg) (Nat.cast_nonneg _)

/-- The exact null distribution function is monotone. -/
theorem expectedCDF_mono (cluster : ι → κ) (L n : ι → ℕ) :
    Monotone (expectedCDF cluster L n) := by
  intro s t hst
  unfold expectedCDF
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => measureReal_mono ?_)
    (Nat.cast_nonneg _)
  exact fun k (hk : _ ≤ s) => show _ ≤ t from hk.trans hst

/-- **The simulated distribution function estimates the exact one without bias.** If, under a
probability measure `P`, every simulated count `S ω r i` has the fitted neutral law `Po(λ̂ᵢ)` of
its element, then the expectation of the simulated distribution function is `expectedCDF`,
provided there is at least one replicate (`Nonempty ρ`). Only the laws of the single counts
enter, not their joint law. -/
theorem integral_simulatedCDF [Fintype ρ] [Nonempty ρ] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ρ → ι → ℕ}
    (hS : ∀ r i, HasLaw (fun ω => S ω r i) (poissonMeasure (fittedMean cluster L n i)) P)
    (t : ℝ) :
    ∫ ω, simulatedCDF cluster L n (S ω) t ∂P = expectedCDF cluster L n t := by
  set f : ι → ℕ → ℝ := fun i k =>
    if upperTail (poissonMeasure (fittedMean cluster L n i)) k ≤ t then 1 else 0 with hf
  have hint : ∀ r i, Integrable (fun ω => f i (S ω r i)) P := fun r i =>
    (hS r i).integrable_comp (f := f i) ((integrable_const (1 : ℝ)).mono'
      Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => by simp only [hf]; split_ifs <;> simp))
  have hterm : ∀ r i, ∫ ω, f i (S ω r i) ∂P =
      (poissonMeasure (fittedMean cluster L n i)).real
        {k | upperTail (poissonMeasure (fittedMean cluster L n i)) k ≤ t} := by
    intro r i
    rw [show (fun ω => f i (S ω r i)) = f i ∘ fun ω => S ω r i from rfl,
      (hS r i).integral_comp Measurable.of_discrete.aestronglyMeasurable,
      ← integral_indicator_one (MeasurableSet.of_discrete)]
    rfl
  have hsim : ∀ ω, simulatedCDF cluster L n (S ω) t =
      (∑ r, ∑ i, f i (S ω r i)) / (Fintype.card ρ * Fintype.card ι) := by
    intro ω
    rw [simulatedCDF, Finset.natCast_card_filter, ← Finset.univ_product_univ,
      Finset.sum_product]
  have hR : (Fintype.card ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp_rw [hsim]
  rw [integral_div, integral_finsetSum _ fun r _ => integrable_finsetSum _ fun i _ => hint r i]
  simp_rw [integral_finsetSum _ fun i _ => hint _ i, hterm, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, expectedCDF]
  rw [mul_div_mul_left _ _ hR]

/-- **The null `p` values are super-uniform:** `F(t) ≤ t` for `t ∈ [0, 1]` for the exact null
distribution function `F = expectedCDF`. A count with a Poisson law has an upper-tail `p` value
with `P(p ≤ t) ≤ t`
(`MathlibExt.Probability.Statistics.ExactTests.isValidPValue_upperTailPValue`), with equality
exactly at `t = 0` and at the attainable values of `p`; between them the inequality is strict, as
the law has atoms. -/
theorem expectedCDF_le (cluster : ι → κ) (L n : ι → ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    expectedCDF cluster L n t ≤ t := by
  have hterm : ∀ r : ℝ≥0,
      (poissonMeasure r).real {k | upperTail (poissonMeasure r) k ≤ t} ≤ t := fun r =>
    ENNReal.toReal_le_of_le_ofReal ht0
      (isValidPValue_upperTailPValue (X := id) HasLaw.id t ⟨ht0, ht1⟩)
  unfold expectedCDF
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0, ht0]
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    calc ∑ i, (poissonMeasure (fittedMean cluster L n i)).real
          {k | upperTail (poissonMeasure (fittedMean cluster L n i)) k ≤ t}
        ≤ ∑ _i : ι, t := Finset.sum_le_sum fun i _ => hterm _
      _ = t * Fintype.card ι := by simp [mul_comm]

/-- The false discovery rate estimate is nonnegative. -/
theorem fdrEstimate_nonneg [Fintype τ] [Fintype ρ] [DecidableEq C] (chrom : ι → C)
    (replicationTiming chromatin gcContent geneDensity : ι → ℝ) (occ : ι → τ → ℕ)
    (M N : τ → ℕ)
    (K : ChromosomeKMeans chrom
      (covariates replicationTiming chromatin gcContent geneDensity occ M N))
    (L n : ι → ℕ) (sim : ρ → ι → ℕ) (t : ℝ) :
    0 ≤ fdrEstimate chrom replicationTiming chromatin gcContent geneDensity occ M N K L n sim t :=
  div_nonneg (simulatedCDF_nonneg _ _ _ _ _) (observedCDF_nonneg _ _ _ _)

end Test

end Domains.Biology.CancerGenomics.PoissonExcessMutation
