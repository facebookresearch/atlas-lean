/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.HaplotypeDosageQTLDefs

/-! # Tests for genotype multiplicities and the packaged QTL model -/

open WantedExt.Biology.HaplotypeDosageQTLWanted

variable (d : Diallel)

-- Positions are distinct even if their labels agree. Four identical homologs yield six pairs.
example (g : Geno d) (k : Hap d) (hg : g.toMultiset = k ::ₘ k ::ₘ k ::ₘ k ::ₘ 0) :
    haplotypeMultiplicity d g k = 4 ∧ diplotypeMultiplicity d g s(k, k) = 6 := by
  rw [haplotypeMultiplicity, diplotypeMultiplicity, hg]
  change _ ∧ Multiset.count (k ::ₘ k ::ₘ 0) _ = 6
  simp [Multiset.powersetCard_cons, Multiset.powersetCard_one]

-- The packaged cutoff and decision rule use the same stratified scan.
example (P : InheritancePosterior d) (b : BayesianSpecification d) (y : Observation d → ℝ)
    (level : ℝ) (hl : level ∈ Set.Ioo (0 : ℝ) 1) (j : Fin d.loci) :
    let M := haplotypeDosageQTLModel d P b y level hl
    M.selected j ↔ j ∈ d.scan ∧ M.cutoff < M.score j := Iff.rfl

-- Leaving out a chromosome excludes the scanned locus, even if it is a relationship locus.
example (j : Fin d.loci) : j ∉ outsideChromosome d j := by
  simp [outsideChromosome]
