/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.PoissonExcessMutation
import MathlibExt.Probability.Distributions.PoissonGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the Poisson excess-mutation test.

* eq. (1) on two trinucleotides, one of them absent from the genome, and a coordinate of the
  covariate vector;
* `k`-means clusterings on each chromosome: one cluster per chromosome, singleton clusters, the
  assignment at which a run of Lloyd's algorithm stops, and distinct labels on distinct
  chromosomes;
* eq. (2) on three elements in two clusters, eq. (3) on them, the `p` value `1` of an element
  without mutations, and the conservativeness theorem at half the estimated rate;
* one element with fitted mean `1`: the exact null distribution function is not uniform,
  `F(9/10) = 1 - e^{-1} < 9/10`; four simulated counts give `F_exp(9/10) = 1/2`; with `100`
  replicates the expectation of the simulated distribution function is the exact one, and with
  none it is not;
* the false discovery rate estimate of that element at `p* = 9/10` is `1/2`; for two elements
  with counts `0` and `2` and simulated counts `1` it is `2`, more than `1`. -/

open Domains.Biology.CancerGenomics.PoissonExcessMutation
open MathlibExt.Probability.Statistics.ExactTests (upperTail upperTail_antitone)
open MathlibExt.Probability.FiniteProbability (standardize sampleMean sampleVar
  sampleMean_eq_sum_div)
open Cslib.MachineLearning.KMeans (Nearest centers IsRun)
open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal

namespace DomainsTest.Biology.CancerGenomics.PoissonExcessMutation

/-! ### Eq. (1) and the covariate vector -/

/-- An element with two occurrences of a trinucleotide that carries `3` mutations over its `6`
genomic occurrences, and one of a trinucleotide with `4` mutations over `8` occurrences:
`μ = 2 · 3 / 6 + 1 · 4 / 8 = 3 / 2`. -/
example : trinucleotideExpectation (fun (_ : Fin 1) => ![2, 1]) ![3, 4] ![6, 8] 0 = 3 / 2 := by
  norm_num [trinucleotideExpectation, Fin.sum_univ_two]

/-- A trinucleotide absent from the genome contributes `0`. -/
example : trinucleotideExpectation (fun (_ : Fin 1) => ![0, 1]) ![5, 4] ![0, 8] 0 = 1 / 2 := by
  norm_num [trinucleotideExpectation, Fin.sum_univ_two]

/-- The replication timings `(1, 3)` standardize to `(-1, 1)`. -/
theorem standardize_one_three : standardize ![(1 : ℝ), 3] = ![-1, 1] := by
  have hm : sampleMean ![(1 : ℝ), 3] = 2 := by
    norm_num [sampleMean_eq_sum_div, Fin.sum_univ_two]
  have hv : sampleVar ![(1 : ℝ), 3] = 1 := by
    norm_num [MathlibExt.Probability.FiniteProbability.sampleVar, hm, Fin.sum_univ_two]
  ext i
  fin_cases i <;> norm_num [standardize, hm, hv]

/-- The first coordinate of the covariate vector is the standardized replication timing. -/
example : covariates ![(1 : ℝ), 3] 0 0 0 (fun _ (_ : Fin 1) => 0) 0 0 0 0 = -1 := by
  simp [covariates, standardize_one_three]

/-! ### `k`-means clusterings on each chromosome -/

/-- One cluster on each chromosome: every element is then nearest to its own centroid, the only
one of its chromosome. -/
def oneCluster {ι C : Type*} [Fintype ι] [DecidableEq C] (chrom : ι → C)
    (hchrom : Function.Surjective chrom) (x : ι → EuclideanSpace ℝ (Fin 5)) :
    ChromosomeKMeans chrom x where
  k _ := 1
  assign _ _ := 0
  nonempty c j := ⟨⟨(hchrom c).choose, (hchrom c).choose_spec⟩, Subsingleton.elim _ _⟩
  nearest c i j := by rw [Subsingleton.elim j 0]

/-- When every cluster holds a single point, its centroid is that point, so every point is
nearest to the centroid of its own cluster. -/
theorem nearest_centers_of_injective {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {x : ι → E} {a : ι → Fin k} (ha : Function.Injective a) :
    Nearest x (centers x a) a := by
  intro i j
  have hc : centers x a (a i) = x i := by
    have hf : (univ.filter fun i' => a i' = a i) = {i} := by
      ext i'
      simp [ha.eq_iff]
    simp [centers, Cslib.MachineLearning.KMeans.centroid, hf]
  rw [hc, sub_self, norm_zero]
  exact norm_nonneg _

/-- Two elements on one chromosome, each in a cluster of its own. -/
def twoClusters (x : Fin 2 → EuclideanSpace ℝ (Fin 5)) :
    ChromosomeKMeans (fun _ : Fin 2 => (0 : Fin 1)) x where
  k _ := 2
  assign _ i := i.1
  nonempty _ j := ⟨⟨j, Subsingleton.elim _ _⟩, rfl⟩
  nearest _ := nearest_centers_of_injective fun _ _ h => Subtype.ext h

/-- The two elements are in different clusters. -/
example (x : Fin 2 → EuclideanSpace ℝ (Fin 5)) :
    (twoClusters x).cluster 0 ≠ (twoClusters x).cluster 1 := by
  simp [ChromosomeKMeans.cluster, twoClusters]

/-- An assignment at which a run of Lloyd's algorithm stops, `as (T + 1) = as T`, is nearest to
the centroids it gives: the condition `ChromosomeKMeans.nearest`. -/
example {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    {x : ι → E} {as : ℕ → ι → Fin k} {cs : ℕ → Fin k → E} (h : IsRun x as cs) {T : ℕ}
    (hT : as (T + 1) = as T) : Nearest x (centers x (as T)) (as T) := by
  have hn := (h T).2
  rwa [(h T).1, hT] at hn

/-- Elements on different chromosomes are in different clusters, though each chromosome has a
single cluster, of index `0`. -/
example (x : Fin 2 → EuclideanSpace ℝ (Fin 5)) :
    (oneCluster id Function.surjective_id x).cluster 0 ≠
      (oneCluster id Function.surjective_id x).cluster 1 := by
  simp [ChromosomeKMeans.cluster]

/-! ### Eqs. (2) and (3) on three elements in two clusters

Elements `0` and `1` form the cluster `true`, with lengths `100` and `300` and counts `1` and `3`;
element `2` forms the cluster `false`, with length `50` and no mutation. -/

/-- The clusters. -/
def cluster : Fin 3 → Bool := ![true, true, false]

/-- The repeat-masked lengths. -/
def len : Fin 3 → ℕ := ![100, 300, 50]

/-- The mutation counts. -/
def count : Fin 3 → ℕ := ![1, 3, 0]

/-- Eq. (2): the cluster `true` has rate `(1 + 3) / (100 + 300) = 1 / 100`. -/
theorem clusterRate_true : clusterRate cluster len count true = 1 / 100 := by
  have h : ({i | cluster i = true} : Finset (Fin 3)) = {0, 1} := by decide
  rw [clusterRate_eq, h]
  norm_num [len, count]

/-- The cluster `false` has rate `0`. -/
theorem clusterRate_false : clusterRate cluster len count false = 0 := by
  have h : ({i | cluster i = false} : Finset (Fin 3)) = {2} := by decide
  rw [clusterRate_eq, h]
  norm_num [count]

/-- Eq. (3): element `0`, with fitted mean `1 / 100 · 100 = 1` and one mutation, has
`p = 1 - e^{-1}`. -/
theorem pValue_zero : pValue cluster len count 0 = 1 - exp (-1) := by
  rw [pValue_eq, show cluster 0 = true from rfl, clusterRate_true]
  norm_num [len, count]

/-- Element `1`, with fitted mean `3` and three mutations, has
`p = 1 - e^{-3} (1 + 3 + 9 / 2)`. -/
example : pValue cluster len count 1 = 1 - exp (-3) * (1 + 3 + 9 / 2) := by
  rw [pValue_eq, show cluster 1 = true from rfl, clusterRate_true]
  norm_num [len, count, Finset.sum_range_succ, Nat.factorial]
  ring

/-- Element `2` has no mutation, so `p = 1`: the atom of the null distribution of `p`. -/
example : pValue cluster len count 2 = 1 := by
  simp [pValue_eq, count]

/-- At half the estimated rate, the `p` value of element `0` is at most the reported one. -/
example : upperTail (poissonMeasure ((1 / 200 : ℝ≥0) * len 0)) (count 0) ≤
    pValue cluster len count 0 :=
  upperTail_le_pValue (by rw [show cluster 0 = true from rfl, clusterRate_true]; norm_num)

/-! ### Fitted mean `1`: null and simulated distribution functions -/

/-- `P(K ≥ 1) = 1 - e^{-1}` for `K ~ Po(1)`. -/
theorem upperTail_one_one : upperTail (poissonMeasure 1) 1 = 1 - exp (-1) := by
  change (poissonMeasure 1).real (Set.Ici 1) = _
  simp [poissonMeasure_real_Ici]

/-- The `p` value of a `Po(1)` count is at most `9 / 10` exactly when the count is positive. -/
theorem setOf_upperTail_le : {k : ℕ | upperTail (poissonMeasure 1) k ≤ 9 / 10} = Set.Ici 1 := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · intro h
    by_contra hk
    obtain rfl : k = 0 := by omega
    have h0 : upperTail (poissonMeasure 1) 0 = 1 := by
      change (poissonMeasure 1).real (Set.Ici 0) = 1
      simp
    linarith
  · intro hk
    have h1 := upperTail_antitone (poissonMeasure 1) hk
    rw [upperTail_one_one] at h1
    have := Real.exp_neg_one_gt_d9
    linarith

/-- The same, pointwise. -/
theorem upperTail_le_iff (k : ℕ) : upperTail (poissonMeasure 1) k ≤ 9 / 10 ↔ 1 ≤ k := by
  have h := congrArg (k ∈ ·) setOf_upperTail_le
  simpa using h

/-- When all the elements are in one cluster, the fitted mean of element `i` is
`(∑ nⱼ) / (∑ Lⱼ) · Lᵢ`. -/
theorem coe_fittedMean_of_forall_eq {ι κ : Type*} [Fintype ι] [DecidableEq κ] {cl : ι → κ}
    (hc : ∀ i j, cl i = cl j) (L n : ι → ℕ) (i : ι) :
    (fittedMean cl L n i : ℝ) = (∑ j, (n j : ℝ)) / (∑ j, (L j : ℝ)) * L i := by
  rw [coe_fittedMean, clusterRate_eq, Finset.filter_true_of_mem fun j _ => hc j i]

/-- An element of length `1` with one mutation, alone, has fitted mean `1`, however it is
labelled. -/
theorem fittedMean_single {κ : Type*} [DecidableEq κ] (cl : Fin 1 → κ) (i : Fin 1) :
    fittedMean cl (fun _ => 1) (fun _ => 1) i = 1 := by
  rw [← NNReal.coe_inj, coe_fittedMean_of_forall_eq fun i j => by rw [Subsingleton.elim i j]]
  simp

/-- The exact null distribution function of that element at `9 / 10` is `1 - e^{-1}`. -/
theorem expectedCDF_single {κ : Type*} [DecidableEq κ] (cl : Fin 1 → κ) :
    expectedCDF cl (fun _ => 1) (fun _ => 1) (9 / 10) = 1 - exp (-1) := by
  rw [expectedCDF, Fin.sum_univ_one, fittedMean_single, setOf_upperTail_le]
  simp [poissonMeasure_real_Ici]

/-- It lies strictly below the uniform distribution function at `9 / 10`. -/
example : expectedCDF (fun _ : Fin 1 => ()) (fun _ => 1) (fun _ => 1) (9 / 10) < 9 / 10 := by
  rw [expectedCDF_single]
  have := Real.exp_neg_one_gt_d9
  linarith

/-- Four simulated counts `0, 1, 2, 0`: two of the four simulated `p` values are at most
`9 / 10`, so `F_exp(9/10) = 1 / 2`. -/
theorem simulatedCDF_single {κ : Type*} [DecidableEq κ] (cl : Fin 1 → κ) :
    simulatedCDF cl (fun _ => 1) (fun _ => 1) (fun r _ => ![0, 1, 2, 0] r) (9 / 10) = 1 / 2 := by
  rw [simulatedCDF]
  simp_rw [fittedMean_single, upperTail_le_iff]
  have h : #{x : Fin 4 × Fin 1 | 1 ≤ ![0, 1, 2, 0] x.1} = 2 := by decide
  rw [h]
  norm_num

/-- One hundred simulated counts that all equal one `Po(1)` draw `ω` have the right marginal
laws, so the expectation of the simulated distribution function is the exact one,
`1 - e^{-1}`. -/
example : ∫ ω, simulatedCDF (fun _ : Fin 1 => ()) (fun _ => 1) (fun _ => 1)
    (fun (_ : Fin 100) _ => ω) (9 / 10) ∂(poissonMeasure 1) = 1 - exp (-1) := by
  rw [integral_simulatedCDF (fun _ i => by rw [fittedMean_single]; exact HasLaw.id),
    expectedCDF_single]

/-- `integral_simulatedCDF` needs a replicate: with none, the simulated distribution function is
`0 / 0 = 0` at `t = 1`, while the exact one is `1`. -/
example : simulatedCDF (fun _ : Fin 1 => ()) (fun _ => 1) (fun _ => 1) (fun (_ : Fin 0) _ => 0) 1 =
      0 ∧
    expectedCDF (fun _ : Fin 1 => ()) (fun _ => 1) (fun _ => 1) 1 = 1 := by
  refine ⟨by simp [simulatedCDF], ?_⟩
  have hset : {k : ℕ | upperTail (poissonMeasure 1) k ≤ 1} = Set.univ :=
    Set.eq_univ_of_forall fun _ => measureReal_le_one
  rw [expectedCDF, Fin.sum_univ_one, fittedMean_single, hset]
  simp

/-- The observed `p` value `1 - e^{-1}` of that element is at most `9 / 10`, so `F_obs = 1`. -/
theorem observedCDF_single {κ : Type*} [DecidableEq κ] (cl : Fin 1 → κ) :
    observedCDF cl (fun _ => 1) (fun _ => 1) (9 / 10) = 1 := by
  have hp : pValue cl (fun _ => 1) (fun _ => 1) 0 ≤ 9 / 10 := by
    rw [pValue, fittedMean_single, upperTail_le_iff]
  rw [observedCDF, Finset.filter_true_of_mem fun i _ => by fin_cases i; exact hp]
  simp

/-! ### The false discovery rate estimate -/

/-- One element, on one chromosome with one cluster, with the four simulated counts above: the
estimate at `p* = 9 / 10` is `(1 / 2) / 1 = 1 / 2`, whatever the covariates. -/
example (rt ch gc gd : Fin 1 → ℝ) :
    fdrEstimate (fun _ : Fin 1 => (0 : Fin 1)) rt ch gc gd (fun _ (_ : Fin 1) => 0) 0 0
      (oneCluster _ (fun _ => ⟨0, Subsingleton.elim _ _⟩) _) (fun _ => 1) (fun _ => 1)
      (fun r _ => ![0, 1, 2, 0] r) (9 / 10) = 1 / 2 := by
  rw [fdrEstimate, simulatedCDF_single, observedCDF_single, div_one]

/-- Two elements of length `1` in one cluster, with counts `0` and `2`, have fitted means `1`. -/
theorem fittedMean_pair {κ : Type*} [DecidableEq κ] {cl : Fin 2 → κ} (hc : ∀ i j, cl i = cl j)
    (i : Fin 2) : fittedMean cl (fun _ => 1) ![0, 2] i = 1 := by
  rw [← NNReal.coe_inj, coe_fittedMean_of_forall_eq hc]
  norm_num [Fin.sum_univ_two]

/-- **The estimate can exceed `1`.** For those two elements, with one simulated count `1` each,
every simulated `p` value `1 - e^{-1}` is at most `9 / 10`, but only the observed one of the
element with two mutations is: the estimate at `9 / 10` is `1 / (1 / 2) = 2`. -/
example :
    fdrEstimate (fun _ : Fin 2 => (0 : Fin 1)) 0 0 0 0 (fun _ (_ : Fin 1) => 0) 0 0
      (oneCluster _ (fun _ => ⟨0, Subsingleton.elim _ _⟩) _) (fun _ => 1) ![0, 2]
      (fun (_ : Fin 1) _ => 1) (9 / 10) = 2 := by
  set K := oneCluster (fun _ : Fin 2 => (0 : Fin 1)) (fun _ => ⟨0, Subsingleton.elim _ _⟩)
    (covariates (0 : Fin 2 → ℝ) 0 0 0 (fun _ (_ : Fin 1) => 0) 0 0)
  have hc : ∀ i j, K.cluster i = K.cluster j := fun _ _ => rfl
  have hsim : simulatedCDF K.cluster (fun _ => 1) ![0, 2] (fun (_ : Fin 1) _ => 1) (9 / 10) =
      1 := by
    rw [simulatedCDF, Finset.filter_true_of_mem fun x _ => by
      rw [fittedMean_pair hc, upperTail_le_iff]]
    simp
  have hobs : observedCDF K.cluster (fun _ => 1) ![0, 2] (9 / 10) = 1 / 2 := by
    have h : (univ.filter fun i => pValue K.cluster (fun _ => 1) ![0, 2] i ≤ 9 / 10) = {1} := by
      ext i
      fin_cases i <;> simp [pValue, fittedMean_pair hc, upperTail_le_iff]
    rw [observedCDF, h]
    norm_num
  rw [fdrEstimate, hsim, hobs]
  norm_num

end DomainsTest.Biology.CancerGenomics.PoissonExcessMutation
