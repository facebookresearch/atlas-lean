/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.JointCumulantReparametrization

/-!
# Tests for the joint-cumulant coordinates of haplotype frequencies

* On one locus with frequencies `1/4` and `3/4`, the first cumulant is the allele frequency `3/4`.
* The hypotheses of `cumulant_reparametrization` hold together for the uniform frequencies on two
  loci, and its conclusions then give the frequencies back from the cumulants.
* `cumulant_reparametrization_of_nonneg` applies on one locus with frequencies `0` and `1`, and
  inclusion-exclusion recovers the zero frequency.
-/

open Finset

namespace DomainsTest.Biology.StatisticalGenetics.JointCumulantReparametrization

open WantedExt.Biology.JointCumulantReparametrizationWanted

/-- Frequencies on one locus: `1/4` for the allele coded `false`, `3/4` for `true`. -/
noncomputable def θ₁ : Haplotype 1 → ℝ := fun h => if h 0 then 3 / 4 else 1 / 4

/-- The first cumulant of one locus is the frequency `3/4` of the allele coded `true`. -/
example : cumulant θ₁ {0} = 3 / 4 := by
  have hpos : ∀ h, 0 < θ₁ h ∧ θ₁ h < 1 := fun h => by
    unfold θ₁; split_ifs <;> norm_num
  have hsum : ∑ h, θ₁ h = 1 := by
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    simp [θ₁]
    norm_num
  obtain ⟨-, -, -, -, h1, -⟩ := cumulant_reparametrization 1 θ₁ hpos hsum
  rw [h1, moment, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp [θ₁]

/-- For the uniform frequencies on two loci, every hypothesis holds and the cumulants recover
each frequency `1/4` by inclusion-exclusion. -/
example (h : Haplotype 2) :
    frequencyOfCumulants (cumulant fun _ : Haplotype 2 => (1 / 4 : ℝ)) h = 1 / 4 := by
  have hcard : Fintype.card (Haplotype 2) = 4 := by simp
  have hpos : ∀ h : Haplotype 2, 0 < (fun _ => (1 / 4 : ℝ)) h ∧ (fun _ => (1 / 4 : ℝ)) h < 1 :=
    fun _ => by norm_num
  have hsum : ∑ _h : Haplotype 2, (1 / 4 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, hcard]; norm_num
  obtain ⟨-, -, -, h4, -⟩ := cumulant_reparametrization 2 (fun _ => (1 / 4 : ℝ)) hpos hsum
  exact h4 h

/-- Frequencies on one locus with a zero: `0` for the allele coded `false`, `1` for `true`. -/
noncomputable def θ₀ : Haplotype 1 → ℝ := fun h => if h 0 then 1 else 0

/-- `cumulant_reparametrization_of_nonneg` applies with a zero frequency, and inclusion-exclusion
recovers that frequency `0` from the cumulants. -/
example : frequencyOfCumulants (cumulant θ₀) (fun _ => false) = 0 := by
  have hnn : ∀ h, 0 ≤ θ₀ h := fun h => by
    unfold θ₀; split_ifs <;> norm_num
  have hsum : ∑ h, θ₀ h = 1 := by
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    simp [θ₀]
  obtain ⟨-, -, -, h4, -⟩ := cumulant_reparametrization_of_nonneg 1 θ₀ hnn hsum
  rw [h4]
  simp [θ₀]

end DomainsTest.Biology.StatisticalGenetics.JointCumulantReparametrization
