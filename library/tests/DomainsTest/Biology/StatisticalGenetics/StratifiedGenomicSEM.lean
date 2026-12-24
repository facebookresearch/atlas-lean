/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.StratifiedGenomicSEM

/-! # Stratified genomic SEM enrichment: a one-factor instance with no traits

With no traits the generalized weighted least-squares discrepancy is identically zero, so every
choice of loadings and variances minimizes it and both fit hypotheses hold. Two SNPs, one of
them in the annotation, give the SNP share `1 / 2`; the factor enrichment is then `1` for an
annotation factor variance share of `1 / 2` and `3 / 2` for a share of `3 / 4`. -/

open Matrix WantedExt.Biology.GenomicSEMWanted WantedExt.Biology.StratifiedGenomicSEMWanted
open MathlibExt.Biology.StatisticalGenetics.StratifiedLDScore
open MathlibExt.Probability.Statistics.Measurement

namespace DomainsTest.Biology.StatisticalGenetics.StratifiedGenomicSEM

/-- The LD-score input with no traits. -/
noncomputable def noTraits : LDSCInput 0 where
  S := 0
  VS := 0
  symmetric := Matrix.isSymm_zero
  positiveDefinite := ⟨Subsingleton.elim _ _, fun x hx => absurd (Subsingleton.elim x 0) hx⟩

lemma discrepancy_noTraits (C : Matrix (Fin 0) (Fin 0) ℝ) : discrepancy noTraits C = 0 := by
  simp [discrepancy, dotProduct]

/-- The annotation containing the first of two SNPs. -/
def firstSNP : Fin 2 → Bool := fun i => decide (i = 0)

lemma catSize_firstSNP : catSize firstSNP true = 1 := by decide

/-- The enrichments of the no-trait instance with genome-wide factor variance `2` and annotation
factor variance `a`. -/
noncomputable def oneFactor (a : ℝ) :=
  stratifiedGenomicSEMEnrichment 0 1 2 (by norm_num) firstSNP (by rw [catSize_firstSNP]; norm_num)
    noTraits noTraits ∅ 0 (fun t => t.elim0) (fun v => diagonal v)
    (fun v f => diagonal_apply_eq v f) (fun _ => 2) (fun _ => a) Fin.elim0 Fin.elim0
    (isMinOn_iff.2 fun _ _ => by simp [discrepancy_noTraits])
    (isMinOn_iff.2 fun _ _ => by simp [discrepancy_noTraits])

/-- Equal variance and SNP shares, `1 / 2`, give factor enrichment `1`. -/
example : (oneFactor 1).val.1 0 = 1 := by
  rw [(oneFactor 1).property.1 0]
  simp only [varianceEnrichment, catSize_firstSNP]
  norm_num

/-- A variance share of `3 / 4` against the SNP share `1 / 2` gives factor enrichment `3 / 2`,
which exceeds `1`. -/
example : (oneFactor (3 / 2)).val.1 0 = 3 / 2 ∧ 1 < (oneFactor (3 / 2)).val.1 0 := by
  have h := (oneFactor (3 / 2)).property.1 0
  simp only [varianceEnrichment, catSize_firstSNP] at h
  refine ⟨by rw [h]; norm_num, ?_⟩
  exact ((oneFactor (3 / 2)).property.2.2.1 0 (by norm_num)).2.2
    (by rw [catSize_firstSNP]; norm_num)

/-- The general comparisons apply to any real numbers, with no fit: `-3 / -10` equals the SNP
share `3 / 10`, so the enrichment is `1`, and `-1 / -2 = 1 / 2` exceeds it, so the enrichment
exceeds `1`. -/
example : varianceEnrichment 10 3 (-3) (-10) = 1 ∧ 1 < varianceEnrichment 10 3 (-1) (-2) :=
  ⟨(varianceEnrichment_eq_one_iff (by norm_num) (by norm_num) _ _).2 (by norm_num),
    (one_lt_varianceEnrichment_iff (by norm_num) (by norm_num) _ _).2 (by norm_num)⟩

/-- With no annotated SNP the SNP share is `0`, which `stratifiedGenomicSEMEnrichment` excludes;
`varianceEnrichment` is still defined there and, real division being total, equals `0`. -/
example : varianceEnrichment 10 0 1 2 = 0 := by
  simp [varianceEnrichment]

end DomainsTest.Biology.StatisticalGenetics.StratifiedGenomicSEM
