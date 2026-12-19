/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ConstrainedAlleleSpecificCopyNumberFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Tests for the D-CACF solution

Two instances with one segment of length `1` and one sample:

* one clone (the normal one) and observed allele-specific fractional copy numbers `1` and `1`:
  the diploid mixture fits them exactly, so the solution has objective `0`;
* two clones and observed values `2` and `1`, with `cmax = 4`, `umin = 1/2` and `θ = 1`: a
  tumour clone with two copies of allele A and all of the weight fits them exactly, so the
  solution has objective `0` and its A-allele fractional copy number is `2`, not the value `1`
  of the diploid mixture. -/

noncomputable section

namespace DomainsTest.Biology.CancerGenomics.ConstrainedAlleleSpecificCopyNumberFactorization

open Convexity Domains.Biology.CancerGenomics.FractionalCopyNumber
open WantedExt.Biology.ConstrainedAlleleSpecificCopyNumberFactorizationWanted

-- The D-CACF objective is a sum of nonnegative terms.
private theorem dcacfObjective_nonneg {m n k : ℕ} (ℓ : Fin m → ℕ)
    (FA FB : Matrix (Fin m) (Fin k) ℝ) (X : CopyNumberMixture (Fin m) (Fin n) (Fin k)) :
    0 ≤ dcacfObjective ℓ FA FB X := by
  unfold dcacfObjective dcacfAlleleDeviation
  positivity

-- One segment, one clone and one sample: one copy of each allele.
private def diploid : CopyNumberMixture (Fin 1) (Fin 1) (Fin 1) where
  a := fun _ _ => 1
  b := fun _ _ => 1
  normal := 0
  a_normal _ := rfl
  b_normal _ := rfl
  u _ := StdSimplex.single 0

private theorem diploid_feasible (umin : ℝ) : dcacfFeasible diploid 2 umin 1 :=
  ⟨rfl, fun _ _ => le_rfl, fun i hi => absurd (Subsingleton.elim i _) hi,
    fun _ => Or.inl fun i hi => absurd (Subsingleton.elim i _) hi,
    fun _ => Or.inl fun i hi => absurd (Subsingleton.elim i _) hi⟩

private theorem diploid_objective :
    dcacfObjective (fun _ => 1) (fun _ _ => 1) (fun _ _ => 1) diploid = 0 := by
  simp [dcacfObjective, dcacfAlleleDeviation, CopyNumberMixture.fractionalCopyNumberA,
    CopyNumberMixture.fractionalCopyNumberB, diploid]

-- The solution for observations `1` and `1`, with `cmax = 2`, `umin = 0` and `θ = 1`.
private def diploidSolution :=
  dcacfSolution (m := 1) (n := 1) (k := 1) (fun _ => 1) (fun _ => one_pos) (fun _ _ => 1)
    (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) 2 le_rfl 0 1 (Or.inl rfl)

-- It fits the observations exactly.
example : dcacfObjective (fun _ => 1) (fun _ _ => 1) (fun _ _ => 1) diploidSolution.1 = 0 := by
  refine le_antisymm ?_ (dcacfObjective_nonneg _ _ _ _)
  have h := isMinOn_iff.1 diploidSolution.2.2 diploid (diploid_feasible 0)
  rwa [diploid_objective] at h

-- One segment, two clones and one sample: the tumour clone `1` has two copies of allele A and
-- one of allele B, and all of the weight.
private def gained : CopyNumberMixture (Fin 1) (Fin 2) (Fin 1) where
  a := fun _ i => if i = 0 then 1 else 2
  b := fun _ _ => 1
  normal := 0
  a_normal _ := by simp
  b_normal _ := rfl
  u _ := StdSimplex.single 1

private theorem gained_feasible : dcacfFeasible gained 4 (1 / 2) 1 := by
  refine ⟨rfl, fun _ i => ?_, fun i hi _ => ?_, fun _ => Or.inl fun i hi => ?_,
    fun _ => Or.inl fun _ _ => le_rfl⟩
  · fin_cases i <;> simp [gained]
  · fin_cases i
    · exact absurd rfl hi
    · right
      norm_num [gained]
  · fin_cases i
    · exact absurd rfl hi
    · norm_num [gained]

private theorem gained_objective :
    dcacfObjective (fun _ => 1) (fun _ _ => 2) (fun _ _ => 1) gained = 0 := by
  simp [dcacfObjective, dcacfAlleleDeviation, CopyNumberMixture.fractionalCopyNumberA,
    CopyNumberMixture.fractionalCopyNumberB, gained, Fin.sum_univ_two]

-- The solution for observations `2` and `1`, with `cmax = 4`, `umin = 1/2` and `θ = 1`.
private def gainedSolution :=
  dcacfSolution (m := 1) (n := 2) (k := 1) (fun _ => 1) (fun _ => one_pos) (fun _ _ => 2)
    (fun _ _ => 1) (fun _ _ => zero_le_two) (fun _ _ => zero_le_one) 4 (by norm_num) (1 / 2) 1
    (Or.inl rfl)

-- It fits the observations exactly, so its A-allele fractional copy number is `2`.
example : gainedSolution.1.fractionalCopyNumberA 0 0 = 2 := by
  have hle := isMinOn_iff.1 gainedSolution.2.2 gained gained_feasible
  rw [gained_objective] at hle
  have hzero : dcacfObjective (fun _ => 1) (fun _ _ => 2) (fun _ _ => 1) gainedSolution.1 = 0 :=
    le_antisymm hle (dcacfObjective_nonneg _ _ _ _)
  simp only [dcacfObjective, dcacfAlleleDeviation, Fin.sum_univ_one, Nat.cast_one,
    one_mul] at hzero
  have hA := abs_nonneg (2 - gainedSolution.1.fractionalCopyNumberA 0 0)
  have hB := abs_nonneg (1 - gainedSolution.1.fractionalCopyNumberB 0 0)
  have h2 : |2 - gainedSolution.1.fractionalCopyNumberA 0 0| = 0 := by linarith
  rw [abs_eq_zero, sub_eq_zero] at h2
  exact h2.symm

end DomainsTest.Biology.CancerGenomics.ConstrainedAlleleSpecificCopyNumberFactorization
