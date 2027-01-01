/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.XChromosomeRelationship

/-!
# Tests for the X-chromosome relationship matrix and dosage compensation

One SNP with reference allele frequency `1/2`:

* two males that both carry the reference allele have relationship estimate `1`, and a male that
  carries it and one that does not have `-1`;
* two females that both carry two reference alleles have `2`, and two heterozygous females `0`;
* a male that carries the reference allele and a female that carries two have `√2`.

The relationship matrix has the three estimates as its blocks; the X-linked covariance matrix has
the blocks `d² σ² A^M`, `d σ² A^MF`, `d σ² (A^MF)ᵀ` and `σ² A^F`; and the squared lyonization
coefficient is `1`, `1/2` and `2` in the three scenarios.
-/

open Matrix Domains.Biology.StatisticalGenetics.XChromosomeRelationship

/-- Two males that both carry the reference allele: `Â^M = 1`. -/
example : maleRelationship (fun _ : Fin 1 => 1 / 2) (fun _ (_ : Fin 2) => 1) (by norm_num)
    (fun _ => by norm_num) (fun _ _ => Or.inr rfl) 0 1 = 1 := by
  norm_num [maleRelationship]

/-- A male that carries the reference allele and one that does not: `Â^M = -1`. -/
example : maleRelationship (fun _ : Fin 1 => 1 / 2) (fun _ (j : Fin 2) => if j = 0 then 1 else 0)
    (by norm_num) (fun _ => by norm_num) (fun _ j => by fin_cases j <;> simp) 0 1 = -1 := by
  norm_num [maleRelationship]

/-- Two females that both carry two reference alleles: `Â^F = 2`. -/
example : femaleRelationship (fun _ : Fin 1 => 1 / 2) (fun _ (_ : Fin 2) => 2) (by norm_num)
    (fun _ => by norm_num) (fun _ _ => Or.inr (Or.inr rfl)) 0 1 = 2 := by
  norm_num [femaleRelationship]

/-- Two heterozygous females: `Â^F = 0`. -/
example : femaleRelationship (fun _ : Fin 1 => 1 / 2) (fun _ (_ : Fin 2) => 1) (by norm_num)
    (fun _ => by norm_num) (fun _ _ => Or.inr (Or.inl rfl)) 0 1 = 0 := by
  norm_num [femaleRelationship]

/-- A male that carries the reference allele and a female that carries two: `Â^MF = √2`. -/
example : maleFemaleRelationship (fun _ : Fin 1 => 1 / 2) (fun _ (_ : Fin 1) => 1)
    (fun _ (_ : Fin 1) => 2) (by norm_num) (fun _ => by norm_num) (fun _ _ => Or.inr rfl)
    (fun _ _ => Or.inr (Or.inr rfl)) 0 0 = Real.sqrt 2 := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  simp only [maleFemaleRelationship, Finset.univ_unique, Finset.sum_singleton, Nat.cast_one,
    div_one]
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- The relationship matrix has the three estimates as its blocks. -/
example {N : ℕ} {ι κ : Type*} (p : Fin N → ℝ) (xM : Fin N → ι → ℝ) (xF : Fin N → κ → ℝ)
    (hN : 0 < N) (hp : ∀ i, 0 < p i ∧ p i < 1) (hxM : ∀ i j, xM i j = 0 ∨ xM i j = 1)
    (hxF : ∀ i j, xF i j = 0 ∨ xF i j = 1 ∨ xF i j = 2) (j : ι) (k : κ) :
    relationshipMatrix p xM xF hN hp hxM hxF (.inl j) (.inr k) =
        maleFemaleRelationship p xM xF hN hp hxM hxF j k ∧
      relationshipMatrix p xM xF hN hp hxM hxF (.inr k) (.inl j) =
        maleFemaleRelationship p xM xF hN hp hxM hxF j k := by
  simp [relationshipMatrix]

/-- The blocks of the X-linked covariance matrix. -/
example {ι κ : Type*} (AM : Matrix ι ι ℝ) (AF : Matrix κ κ ℝ) (AMF : Matrix ι κ ℝ) (d σ2 : ℝ)
    (j k : ι) (j' k' : κ) :
    xLinkedCovariance AM AF AMF d σ2 (.inl j) (.inl k) = d ^ 2 * AM j k * σ2 ∧
      xLinkedCovariance AM AF AMF d σ2 (.inr j') (.inr k') = AF j' k' * σ2 ∧
      xLinkedCovariance AM AF AMF d σ2 (.inl j) (.inr k') = d * AMF j k' * σ2 ∧
      xLinkedCovariance AM AF AMF d σ2 (.inr j') (.inl k) = d * AMF k j' * σ2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [xLinkedCovariance] <;> ring

/-- The squared lyonization coefficients are `1`, `1/2` and `2`. -/
example : lyonizationCoefficient .equalVariance ^ 2 = 1 ∧
    lyonizationCoefficient .noCompensation ^ 2 = 1 / 2 ∧
    lyonizationCoefficient .fullCompensation ^ 2 = 2 := by
  refine ⟨by simp [lyonizationCoefficient], ?_, ?_⟩ <;>
    simp [lyonizationCoefficient, Real.sq_sqrt]
