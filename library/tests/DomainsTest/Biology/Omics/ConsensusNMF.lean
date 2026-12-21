/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ConsensusNMF

/-! # Numerical and boundary checks for consensus NMF -/

noncomputable section

open Domains.Biology.Omics.ConsensusNMF
open Cslib.Bioinformatics.MutationalSignatures.ARDNMF (recon)
open Cslib.MachineLearning.KMeans (CentroidPartition)
open Cslib.MachineLearning.NMF (objective)
open Cslib.MachineLearning.Clustering (meanSilhouette)
open Convexity.StdSimplex (normalizeWeightsOrZero_eq_div)
open MathlibExt.Probability.FiniteProbability
  (sampleVarUnbiased sampleVarUnbiased_eq_sum_div sampleMean_eq_sum_div)

private def counts (i : Fin 3) (_ : Unit) : ℝ := 2 * i.val

private theorem sd_counts : Real.sqrt (sampleVarUnbiased fun i => counts i ()) = 2 := by
  norm_num [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, counts, Fin.sum_univ_three,
    Real.sqrt_eq_iff_eq_sq]

-- The input [0,2,4] has sample SD 2; scaling is not centering.
example : scaledCounts counts 2 ⟨(), sd_counts ▸ by norm_num⟩ = 2 := by
  change counts 2 () / Real.sqrt (sampleVarUnbiased fun i => counts i ()) = 2
  rw [sd_counts]
  norm_num [counts]

-- Constant genes cannot be selected, including with zero or one observation.
example {I : Type*} [Fintype I] (a : ℝ) : ¬ 0 < Real.sqrt (sampleVarUnbiased fun _ : I => a) := by
  by_cases h : Fintype.card I = 0
  · simp [sampleVarUnbiased_eq_sum_div, h]
  · simp [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, h]

private def profile (_ : Unit) (k j : Fin 2) : ℝ :=
  if k = 0 then (if j = 0 then 3 else 4) else (if j = 0 then 1 else 0)

-- Rescaling is per component; swapping the two labels moves the (3,4) row to label 1.
example : stacked (fun r k => (2 : ℝ) • profile r (Equiv.swap 0 1 k)) ((), 1) 0 = 3 / 5 := by
  rw [stacked_relabel_rescale profile (fun _ => Equiv.swap 0 1) (fun _ _ => 2) (by norm_num)]
  norm_num [stacked, NormedSpace.normalize, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    profile, Equiv.prodCongrRight, show Real.sqrt 25 = 5 by norm_num [Real.sqrt_eq_iff_eq_sq]]

-- The zero spectrum is not mapped to a unit vector.
example : stacked (fun (_ _ : Unit) (_ : Fin 2) => 0) ((), ()) = 0 := by
  simp [stacked, NormedSpace.normalize, show (fun _ : Fin 2 => (0 : ℝ)) = 0 from rfl]

-- One nonempty cluster of two orthogonal unit programs; the gene-wise median has two
-- coordinates equal to 1/2. In particular it is neither of the original rows.
private def axes (p : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j => if p = j then 1 else 0

private def oneCluster : CentroidPartition axes Finset.univ Unit where
  label _ := ()
  onto _ := ⟨⟨0, Finset.mem_univ _⟩, rfl⟩
  center _ := Cslib.MachineLearning.KMeans.centroid
    (fun p : {p : Fin 2 // p ∈ (Finset.univ : Finset (Fin 2))} => axes p.val) Finset.univ
  center_eq _ := by simp
  nearest _ _ := le_rfl

private theorem medianAxes (j : Fin 2) : consensus oneCluster () j = 1 / 2 := by
  classical
  let i (k : Fin 2) : {p : Fin 2 // p ∈ (Finset.univ : Finset (Fin 2))} := ⟨k, Finset.mem_univ k⟩
  have hu : (Finset.univ : Finset (Fin 2)).val.attach = i 0 ::ₘ i 1 ::ₘ 0 := by decide +kernel
  simp [consensus, oneCluster, hu, axes, i]
  have swap : (1 ::ₘ {(0 : ℝ)} : Multiset ℝ) = 0 ::ₘ {1} := Multiset.cons_swap 1 0 0
  fin_cases j <;> norm_num [Multiset.midpointMedian_eq_sorted, swap, Multiset.sort_cons]

example : programs oneCluster () 0 = 1 / 2 := by
  norm_num [programs, normalizeWeightsOrZero_eq_div, medianAxes, Fin.sum_univ_two]

-- Three nonnegative orthogonal unit rows in one cluster have median zero in every gene.
private def axis3 (p : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j => if p = j then 1 else 0

private def axisCluster : CentroidPartition axis3 Finset.univ Unit where
  label _ := ()
  onto _ := ⟨⟨0, Finset.mem_univ _⟩, rfl⟩
  center _ := Cslib.MachineLearning.KMeans.centroid
    (fun p : {p : Fin 3 // p ∈ (Finset.univ : Finset (Fin 3))} => axis3 p.val) Finset.univ
  center_eq _ := by simp
  nearest _ _ := le_rfl

private theorem zeroMedian (j : Fin 3) : consensus axisCluster () j = 0 := by
  classical
  let i (k : Fin 3) : {p : Fin 3 // p ∈ (Finset.univ : Finset (Fin 3))} := ⟨k, Finset.mem_univ k⟩
  have hu : (Finset.univ : Finset (Fin 3)).val.attach = i 0 ::ₘ i 1 ::ₘ i 2 ::ₘ 0 := by
    decide +kernel
  have move : (1 ::ₘ 0 ::ₘ {(0 : ℝ)} : Multiset ℝ) = 0 ::ₘ 1 ::ₘ {0} := Multiset.cons_swap ..
  have swap : (1 ::ₘ {(0 : ℝ)} : Multiset ℝ) = 0 ::ₘ {1} := Multiset.cons_swap 1 0 0
  simp [consensus, axisCluster, hu, axis3, i]
  fin_cases j <;> norm_num [Multiset.midpointMedian_eq_sorted, move, swap, Multiset.sort_cons]

example : (∀ p, ‖axis3 p‖ = 1) ∧ (∀ p j, 0 ≤ axis3 p j) ∧
    ¬ (∀ k, 0 < ∑ j, consensus axisCluster k j) := by
  refine ⟨fun p => ?_, fun p j => ?_, fun h => ?_⟩
  · fin_cases p <;> norm_num [axis3, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  · simp [axis3, apply_ite]
  · simpa [zeroMedian] using h ()

-- Two differently scaled factorizations of the same nonzero observation reconstruct exactly.
private def runPair (r : Fin 2) : Replicate (K := Unit) (fun (_ _ : Unit) => 6) 0 where
  usage _ _ := if r = 0 then 6 else 3
  spectra _ _ := if r = 0 then 1 else 2
  usage_nonneg _ _ := by split <;> norm_num
  spectra_nonneg _ _ := by split <;> norm_num
  spectra_ne_zero _ := by
    intro h
    have hh := congrFun h ()
    split at hh <;> norm_num at hh
  error_le := by by_cases hr : r = 0 <;>
    norm_num [objective, Matrix.mul_apply, hr]

example : stacked (fun r => (runPair r).spectra) (0, ()) =
    stacked (fun r => (runPair r).spectra) (1, ()) := by
  ext j
  norm_num [stacked, runPair, NormedSpace.normalize, EuclideanSpace.norm_eq,
    show Real.sqrt 4 = 2 by norm_num [Real.sqrt_eq_iff_eq_sq]]

example : ‖stacked (fun r => (runPair r).spectra) (1, ())‖ = 1 :=
  norm_stacked _ ((runPair 1).spectra_ne_zero ())

-- At rank one, the two differently scaled replicates above have identical normalized rows.
-- The all-row consensus fits 6 exactly; having just one label makes silhouette undefined.
private def pairCluster : CentroidPartition (stacked fun r => (runPair r).spectra)
    Finset.univ Unit where
  label _ := ()
  onto _ := ⟨⟨(0, ()), Finset.mem_univ _⟩, rfl⟩
  center _ := Cslib.MachineLearning.KMeans.centroid
    (fun p : {p : Fin 2 × Unit // p ∈ (Finset.univ : Finset (Fin 2 × Unit))} =>
      stacked (fun r => (runPair r).spectra) p.val) Finset.univ
  center_eq _ := by simp
  nearest _ _ := le_rfl

private theorem pairMedian : consensus pairCluster () () = 1 := by
  classical
  let i (k : Fin 2) : {p : Fin 2 × Unit // p ∈ (Finset.univ : Finset (Fin 2 × Unit))} :=
    ⟨(k, ()), Finset.mem_univ _⟩
  have hu : (Finset.univ : Finset (Fin 2 × Unit)).val.attach = i 0 ::ₘ i 1 ::ₘ 0 := by
    decide +kernel
  norm_num [consensus, pairCluster, hu, i, runPair, stacked, NormedSpace.normalize,
    EuclideanSpace.norm_eq, Multiset.midpointMedian_eq_sorted, Multiset.sort_cons,
    show Real.sqrt 4 = 2 by norm_num [Real.sqrt_eq_iff_eq_sq]]

private theorem pairFit : (0 : Unit → ℝ) ≤ (fun _ => 6) ∧
    IsMinOn (residual (programs pairCluster) (fun _ => 6)) (Set.Ici 0) (fun _ => 6) := by
  refine ⟨fun _ => by norm_num, fun v _ => ?_⟩
  norm_num [Domains.Biology.Omics.ConsensusNMF.residual, programs, pairMedian,
    normalizeWeightsOrZero_eq_div, recon]
  exact sq_nonneg _

example : rankDiagnostics runPair ⟨pairCluster, fun k => by cases k; simp [pairMedian]⟩
    ⟨fun _ _ => 6, fun _ => pairFit⟩ = (none, 0) := by
  apply Prod.ext
  · change meanSilhouette _ (fun _ : Fin 2 × Unit => ()) = none
    simp [meanSilhouette, Finset.image_const]
  · change Real.sqrt (objective (Matrix.of _) (Matrix.of _) (Matrix.of (programs pairCluster))) = 0
    norm_num [objective, Matrix.mul_apply, programs, normalizeWeightsOrZero_eq_div, pairMedian]

example : tpm (fun (_ : Unit) (g : Fin 2) => if g = 0 then 1 else 3) () 0 = 250000 := by
  norm_num [tpm, normalizeWeightsOrZero_eq_div, Fin.sum_univ_two]

-- A concrete end-to-end fit: two copies of one program on the scaled counts [0,1,2].
-- The zero cell has no usage, and the all-gene TPM refit is one million, not the raw usage.
private def raw (i : Fin 3) (_ : Unit) : NNReal := 2 * i.val

private theorem raw_eq (i : Fin 3) (m : Unit) : (raw i m : ℝ) = counts i m := by
  simp [raw, counts]

private def selected : Unit ↪ {m // 0 < Real.sqrt (sampleVarUnbiased fun i => (raw i m : ℝ))} where
  toFun m := ⟨m, by cases m; simp only [raw_eq]; rw [sd_counts]; norm_num⟩
  inj' := fun _ _ h => congrArg Subtype.val h

private theorem scaled_raw (i : Fin 3) (j : Unit) :
    scaledCounts (fun i g => (raw i g : ℝ)) i (selected j) = i.val := by
  cases j
  change (raw i () : ℝ) / Real.sqrt (sampleVarUnbiased fun i => (raw i () : ℝ)) = i.val
  simp only [raw_eq, sd_counts]
  unfold counts
  ring

private def replicas (_ : Fin 2) : Replicate (K := Unit)
    (fun i j => scaledCounts (fun i g => (raw i g : ℝ)) i (selected j)) 0 where
  usage i _ := i.val
  spectra _ _ := 1
  usage_nonneg _ _ := by positivity
  spectra_nonneg _ _ := zero_le_one
  spectra_ne_zero _ h := one_ne_zero (congrFun h ())
  error_le := by simp [objective, Matrix.mul_apply, scaled_raw]

private def L : {n : ℕ // 0 < n ∧ n ≤ 2 ∧ n < Fintype.card (Fin 2 × Unit)} := ⟨1, by decide⟩

private abbrev keep := Cslib.MachineLearning.Clustering.retained
  (stacked fun r => (replicas r).spectra) ⟨L.val, L.property.1, L.property.2.2⟩ (Set.Iio 1)

private theorem keep_all : keep = Finset.univ := by
  classical
  have hu : (Finset.univ : Finset (Fin 2 × Unit)) = {(0, ()), (1, ())} := by decide
  ext ⟨r, j⟩
  cases j
  fin_cases r <;> norm_num [keep, Cslib.MachineLearning.Clustering.retained,
    Cslib.MachineLearning.Clustering.localDensity, hu, L, replicas, stacked, Finset.erase_insert,
    Multiset.sort_cons]

private def partition : CentroidPartition (stacked fun r => (replicas r).spectra) keep Unit where
  label _ := ()
  onto _ := ⟨⟨(0, ()), keep_all ▸ Finset.mem_univ _⟩, rfl⟩
  center _ := Cslib.MachineLearning.KMeans.centroid (fun p : ↥keep =>
    stacked (fun r => (replicas r).spectra) p.val) Finset.univ
  center_eq _ := by simp
  nearest _ _ := le_rfl

private theorem consensus_one : consensus partition () () = 1 := by
  classical
  have hc : keep.val.attach.card = 2 := by
    rw [Multiset.card_attach, Finset.card_val, keep_all]
    decide
  simp [consensus, partition, stacked, replicas, NormedSpace.normalize,
    EuclideanSpace.norm_eq, Multiset.midpointMedian_eq_sorted, hc, Multiset.replicate_succ,
    Multiset.sort_cons]

private def fitted (i : Fin 3) (_ : Unit) : ℝ := i.val

private theorem exact_fit : IsConsensusNMF raw selected replicas L 1 partition fitted
    (fun _ _ => 10 ^ 6) := by
  refine ⟨fun k => ?_, fun i => ⟨fun _ => Nat.cast_nonneg _, ?_⟩,
    fun m => ⟨fun _ => by norm_num, ?_⟩⟩
  · cases k
    simp [consensus_one]
  · intro v _
    simp [Domains.Biology.Omics.ConsensusNMF.residual, recon, scaled_raw, programs,
      normalizeWeightsOrZero_eq_div, consensus_one, fitted, sq_nonneg]
  · cases m
    intro v _
    norm_num [Domains.Biology.Omics.ConsensusNMF.residual, tpm, raw, normalizeWeightsOrZero_eq_div,
      recon, Fin.sum_univ_three, fitted]
    positivity

example : ¬ IsConsensusNMF raw selected replicas L 1 partition fitted (fun _ _ => 0) := by
  intro h
  have hbad := (h.2.2 ()).2 (show (fun _ : Unit => (10 ^ 6 : ℝ)) ∈ Set.Ici 0 from
    fun _ => by norm_num)
  norm_num [Domains.Biology.Omics.ConsensusNMF.residual, recon, fitted, tpm, raw,
    normalizeWeightsOrZero_eq_div, Fin.sum_univ_three] at hbad
