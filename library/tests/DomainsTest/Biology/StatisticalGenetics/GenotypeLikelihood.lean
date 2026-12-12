/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.GenotypeLikelihood
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests of biallelic genotype likelihood

Two samples of ploidies three and four with heterozygous dosages one and three,
read depth two with one reference and one alternative read each, and interior
error rates exercise the per-sample reference and alternative products and the
joint product over independent samples.

Source: H. Li, "A statistical framework for SNP calling, mutation discovery, association
mapping and population genetical parameter estimation from sequencing data", Bioinformatics
27 (2011), 2987–2993, Section 2.2, Equation (2), and Section 2.1 (independence),
https://doi.org/10.1093/bioinformatics/btr509.
-/

public section

namespace DomainsTest.Biology.GenotypeLikelihood

open WantedExt.Biology.GenotypeLikelihoodWanted
open MeasureTheory ProbabilityTheory
open scoped unitInterval

private def mTest : Fin 2 → ℕ := fun i => if i.val = 0 then 3 else 4
private def gTest : Fin 2 → ℕ := fun i => if i.val = 0 then 1 else 3
private def kTest : Fin 2 → ℕ := fun _ => 2
private def lTest : Fin 2 → ℕ := fun _ => 1
private noncomputable def epsTest : (i : Fin 2) → Fin (kTest i) → unitInterval :=
  fun i j => if i.val = 0 then (if j.val = 0 then ⟨(1/4 : ℝ), by norm_num⟩ else ⟨(1/2 : ℝ), by
    norm_num⟩) else (if j.val = 0 then ⟨(1/3 : ℝ), by norm_num⟩ else ⟨(1/5 : ℝ), by norm_num⟩)
private lemma hmTest : ∀ i, 1 ≤ mTest i := by
  intro i
  fin_cases i <;> simp [mTest]
private lemma hgTest : ∀ i, gTest i ≤ mTest i := by
  intro i
  fin_cases i <;> simp [gTest, mTest]
private lemma hlTest : ∀ i, lTest i ≤ kTest i := by
  intro i
  norm_num [lTest, kTest]
private lemma filt_ref : Finset.univ.filter (fun j : Fin 2 => j.val < 1) = {0} := by decide
private lemma filt_alt : Finset.univ.filter (fun j : Fin 2 => 1 ≤ j.val) = {1} := by decide
private lemma like0 : likelihoodFormula (mTest 0) (gTest 0) (kTest 0) (lTest 0) (epsTest 0) = 5/24
  := by
  simp [mTest, gTest, kTest, lTest]
  unfold likelihoodFormula
  rw [filt_ref, filt_alt]
  simp [epsTest]
  norm_num
private lemma like1 : likelihoodFormula (mTest 1) (gTest 1) (kTest 1) (lTest 1) (epsTest 1) = 49/240
  := by
  simp [mTest, gTest, kTest, lTest]
  unfold likelihoodFormula
  rw [filt_ref, filt_alt]
  simp [epsTest]
  norm_num
example : (readLaw (mTest 0) (gTest 0) (kTest 0) (epsTest 0)).real
    {orderedReads (kTest 0) (lTest 0)} = 5/24 := by
  have h := (genotype_likelihood 2 mTest gTest kTest lTest epsTest hmTest hgTest hlTest).1 0
  simpa [like0] using h
example : (readLaw (mTest 1) (gTest 1) (kTest 1) (epsTest 1)).real
    {orderedReads (kTest 1) (lTest 1)} = 49/240 := by
  have h := (genotype_likelihood 2 mTest gTest kTest lTest epsTest hmTest hgTest hlTest).1 1
  simpa [like1] using h
example : (jointReadLaw 2 mTest gTest kTest epsTest).real
    {fun i => orderedReads (kTest i) (lTest i)} = 49/1152 := by
  have h := genotype_likelihood 2 mTest gTest kTest lTest epsTest hmTest hgTest hlTest
  obtain ⟨hper, hjoint⟩ := h
  have h0 := hper 0
  have h1 := hper 1
  have hj : (jointReadLaw 2 mTest gTest kTest epsTest).real
      {fun i => orderedReads (kTest i) (lTest i)} =
      (readLaw (mTest 0) (gTest 0) (kTest 0) (epsTest 0)).real {orderedReads (kTest 0) (lTest 0)} *
      (readLaw (mTest 1) (gTest 1) (kTest 1) (epsTest 1)).real {orderedReads (kTest 1) (lTest 1)} :=
        by
    simpa [Fin.prod_univ_two] using hjoint
  rw [hj]
  have e0 : (readLaw (mTest 0) (gTest 0) (kTest 0) (epsTest 0)).real
      {orderedReads (kTest 0) (lTest 0)} = 5/24 := by
    simpa [like0] using h0
  have e1 : (readLaw (mTest 1) (gTest 1) (kTest 1) (epsTest 1)).real
      {orderedReads (kTest 1) (lTest 1)} = 49/240 := by
    simpa [like1] using h1
  rw [e0, e1]
  norm_num

end DomainsTest.Biology.GenotypeLikelihood
