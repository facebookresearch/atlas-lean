/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.HiCMultiReadAllocation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# Tests for Dirichlet–multinomial EM for multi-mapping Hi-C read pairs

A genome of `M = 3` bins has the three bin pairs `p01 = (0, 1)`, `p02 = (0, 2)` and
`p12 = (1, 2)`, enumerated in this order by `e`. Four read pairs align to

| read | alignable bin pairs | kind |
|---|---|---|
| `0` | `p01`, `p02` | multi-read |
| `1` | `p12` | uni-read |
| `2` | `p01`, `p12` | multi-read |
| `3` | `p01`, `p02`, `p12` | multi-read |

with contact probabilities `π = (1/2, 1/6, 1/3)` and spline values `(1/4, 0, 1/8)`, all distinct.
Ground truth from the definitions:

* E-step weights: read `0` has `(3/4, 1/4, 0)`, read `1` has `(0, 0, 1)`, read `2` has
  `(3/5, 0, 2/5)` and read `3` has `(1/2, 1/6, 1/3)`; expected counts `(37/20, 5/12, 26/15)`.
* pseudo-counts `N · Spline = (1, 0, 1/2)`, Dirichlet parameters `(2, 1, 3/2)`; the M-step has
  denominator `4 + 3/2 = 11/2` and values `(57/110, 5/66, 67/165)`.
* allocation: reads `0` and `2` go to `p01` (posterior `3/4` and `3/5`), the uni-read `1` to `p12`,
  and read `3`, whose largest posterior is exactly `1/2`, to no bin pair.
* with origins `z = (p01, p12, p12, p02)`, the joint likelihood is `(1/2)(1/3)(1/3)(1/6) = 1/108`.
* Lemma 1: the observed alignment vector of read `0` has likelihood `1`; the vector of `{p01}` and
  the all-ones vector have likelihood `0`.
* a read with no alignable bin pair is not a multi-read.
* the contact prior is `Dir(2, 1, 3/2)`, whose first coordinate has mean `2 / (9/2) = 4/9`.
-/

@[expose] public section

set_option autoImplicit false

open Domains.Biology.Omics.HiCMultiReadAllocation ProbabilityTheory
  ProbabilityTheory.SetObservedCategorical MeasureTheory Finset

namespace DomainsTest.Biology.Omics.HiCMultiReadAllocation

/-- The bin pair `(0, 1)`. -/
def p01 : BinPair 3 := ⟨(0, 1), by decide⟩

/-- The bin pair `(0, 2)`. -/
def p02 : BinPair 3 := ⟨(0, 2), by decide⟩

/-- The bin pair `(1, 2)`. -/
def p12 : BinPair 3 := ⟨(1, 2), by decide⟩

/-- The position of a bin pair in the enumeration `p01, p02, p12`. -/
def idx (p : BinPair 3) : Fin 3 :=
  if p = p01 then 0 else if p = p02 then 1 else 2

/-- The enumeration `p01 ↦ 0`, `p02 ↦ 1`, `p12 ↦ 2` of the bin pairs. -/
def e : BinPair 3 ≃ Fin 3 where
  toFun := idx
  invFun := ![p01, p02, p12]
  left_inv := by decide
  right_inv := by decide

theorem univ_eq : (univ : Finset (BinPair 3)) = {p01, p02, p12} := by decide

/-- The alignable sets of the four reads. -/
def S : Fin 4 → Finset (BinPair 3) := ![{p01, p02}, {p12}, {p01, p12}, {p01, p02, p12}]

/-- The contact probabilities `(1/2, 1/6, 1/3)`. -/
noncomputable def π (p : BinPair 3) : ℝ := ![1 / 2, 1 / 6, 1 / 3] (idx p)

/-- The spline values `(1/4, 0, 1/8)`. -/
noncomputable def spline (p : BinPair 3) : ℝ := ![1 / 4, 0, 1 / 8] (idx p)

/-- The true origins `(p01, p12, p12, p02)`. -/
def z : Fin 4 → BinPair 3 := ![p01, p12, p12, p02]

theorem π01 : π p01 = 1 / 2 := rfl
theorem π02 : π p02 = 1 / 6 := rfl
theorem π12 : π p12 = 1 / 3 := rfl
theorem spline01 : spline p01 = 1 / 4 := rfl
theorem spline02 : spline p02 = 0 := rfl
theorem spline12 : spline p12 = 1 / 8 := rfl

theorem ne01_02 : p01 ≠ p02 := by decide
theorem ne01_12 : p01 ≠ p12 := by decide
theorem ne02_12 : p02 ≠ p12 := by decide

theorem π_nonneg : ∀ p, 0 ≤ π p := by
  intro p
  have hp : p ∈ (univ : Finset (BinPair 3)) := mem_univ p
  rw [univ_eq] at hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [π01, π02, π12]

/-! ### Reads, indicators and Lemma 1 -/

theorem isUniRead_one : IsUniRead S 1 := by unfold IsUniRead; decide
theorem not_isUniRead_zero : ¬ IsUniRead S 0 := by unfold IsUniRead; decide
theorem isMultiRead_three : IsMultiRead S 3 := by unfold IsMultiRead; decide
theorem not_isMultiRead_one : ¬ IsMultiRead S 1 := by unfold IsMultiRead; decide
theorem isMultiRead_zero : IsMultiRead S 0 := by unfold IsMultiRead; decide

/-- A read with no alignable bin pair is not a multi-read. -/
example : ¬ IsMultiRead (fun _ : Fin 1 => (∅ : Finset (BinPair 3))) 0 := by
  unfold IsMultiRead; decide

theorem alignmentIndicator_values :
    alignmentIndicator S 0 p02 = 1 ∧ alignmentIndicator S 0 p12 = 0 ∧
      alignmentIndicator S 2 p12 = 1 := by decide

theorem originIndicator_values :
    originIndicator z 1 p12 = 1 ∧ originIndicator z 1 p01 = 0 ∧ originIndicator z 3 p02 = 1 := by
  decide

/-- Lemma 1 for read `0`, by unfolding the product over the three bin pairs. -/
theorem alignmentLikelihood_observed : alignmentLikelihood S 0 (alignmentIndicator S 0) = 1 := by
  unfold alignmentLikelihood
  rw [univ_eq, prod_insert (by decide), prod_insert (by decide), prod_singleton]
  have h1 : p01 ∈ S 0 := by decide
  have h2 : p02 ∈ S 0 := by decide
  have h3 : p12 ∉ S 0 := by decide
  simp [alignmentIndicator, h1, h2, h3]

/-- The alignment vector of `{p01}` is not that of read `0` and has likelihood `0`. -/
theorem alignmentLikelihood_other :
    alignmentLikelihood S 0 (fun q => if q = p01 then 1 else 0) = 0 := by
  unfold alignmentLikelihood
  rw [univ_eq, prod_insert (by decide), prod_insert (by decide), prod_singleton]
  have h2 : p02 ∈ S 0 := by decide
  simp [h2, Ne.symm ne01_02]

/-- The all-ones alignment vector claims `p12`, which read `0` does not align to: likelihood `0`. -/
theorem alignmentLikelihood_all_ones : alignmentLikelihood S 0 (fun _ => 1) = 0 := by
  unfold alignmentLikelihood
  rw [univ_eq, prod_insert (by decide), prod_insert (by decide), prod_singleton]
  have h3 : p12 ∉ S 0 := by decide
  simp [h3]

/-! ### Joint likelihood -/

theorem jointLikelihood_z : jointLikelihood π z = 1 / 108 := by
  unfold jointLikelihood
  rw [univ_eq]
  simp only [Fin.prod_univ_four, prod_insert (show p01 ∉ ({p02, p12} : Finset _) by decide),
    prod_insert (show p02 ∉ ({p12} : Finset _) by decide), prod_singleton, originIndicator]
  simp [z, π01, π02, π12, ne01_02, ne01_12, ne02_12, Ne.symm ne01_02, Ne.symm ne01_12,
    Ne.symm ne02_12]
  norm_num

/-- The joint likelihood counts each read: `π01 · π12² · π02`, not `π01 · π12 · π02`. -/
theorem jointLikelihood_z_ne : jointLikelihood π z ≠ 1 / 36 := by
  rw [jointLikelihood_z]
  norm_num

/-! ### Pseudo-counts, prior parameters and the contact prior -/

theorem pseudoCount_values :
    pseudoCount 4 spline p01 = 1 ∧ pseudoCount 4 spline p02 = 0 ∧
      pseudoCount 4 spline p12 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [pseudoCount, spline01, spline02, spline12]

theorem dirichletParam_values :
    dirichletParam 4 spline p01 = 2 ∧ dirichletParam 4 spline p02 = 1 ∧
      dirichletParam 4 spline p12 = 3 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [dirichletParam, spline01, spline02, spline12]

theorem contactPrior_eq : contactPrior e 4 spline = dirichletMeasure ![2, 1, 3 / 2] := by
  unfold contactPrior
  congr 1
  funext m
  fin_cases m
  · exact dirichletParam_values.1
  · exact dirichletParam_values.2.1
  · exact dirichletParam_values.2.2

/-- Under the contact prior `Dir(2, 1, 3/2)`, the contact probability of `p01` has mean `4/9`. -/
theorem contactPrior_mean :
    ∫⁻ θ, ENNReal.ofReal (θ 0) ∂contactPrior e 4 spline = ENNReal.ofReal (4 / 9) := by
  rw [contactPrior_eq, lintegral_dirichletMeasure_apply]
  · congr 1
    simp [Fin.sum_univ_three]
    norm_num
  · intro m
    fin_cases m <;> norm_num

/-- The mean is not the uniform `1/3`: the pseudo-counts move the prior. -/
theorem contactPrior_mean_ne :
    ∫⁻ θ, ENNReal.ofReal (θ 0) ∂contactPrior e 4 spline ≠ ENNReal.ofReal (1 / 3) := by
  rw [contactPrior_mean]
  intro h
  have := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp h
  norm_num at this

/-! ### E-step and M-step -/

theorem responsibility_values :
    responsibility S π 0 p01 = 3 / 4 ∧ responsibility S π 2 p12 = 2 / 5 ∧
      responsibility S π 3 p02 = 1 / 6 ∧ responsibility S π 1 p01 = 0 := by
  have h0 : p01 ∈ S 0 := by decide
  have h2 : p12 ∈ S 2 := by decide
  have h3 : p02 ∈ S 3 := by decide
  have h1 : p01 ∉ S 1 := by decide
  have hS0 : S 0 = {p01, p02} := rfl
  have hS2 : S 2 = {p01, p12} := rfl
  have hS3 : S 3 = {p01, p02, p12} := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [responsibility, ite_eq_left h0, hS0, sum_pair ne01_02, π01, π02]
    norm_num
  · rw [responsibility, ite_eq_left h2, hS2, sum_pair ne01_12, π01, π12]
    norm_num
  · rw [responsibility, ite_eq_left h3, hS3, sum_insert (by decide), sum_pair ne02_12, π01, π02,
      π12]
    norm_num
  · rw [responsibility, ite_eq_right h1]

/-- The E-step weight is normalized over the read's alignable set, not the raw `π01 = 1/2`. -/
theorem responsibility_ne : responsibility S π 0 p01 ≠ 1 / 2 := by
  rw [responsibility_values.1]
  norm_num

theorem expectedCount_p01 : expectedCount S π p01 = 37 / 20 := by
  unfold expectedCount responsibility
  have hS0 : S 0 = {p01, p02} := rfl
  have hS1 : S 1 = {p12} := rfl
  have hS2 : S 2 = {p01, p12} := rfl
  have hS3 : S 3 = {p01, p02, p12} := rfl
  rw [Fin.sum_univ_four, hS0, hS1, hS2, hS3]
  simp [sum_pair ne01_02, sum_pair ne01_12, sum_insert (show p01 ∉ ({p02, p12} : Finset _) by
    decide), sum_pair ne02_12, π01, π02, π12, ne01_12]
  norm_num

theorem mStep_p01 : mStep S spline π p01 = 57 / 110 := by
  unfold mStep mapStep pseudoCount
  rw [expectedCount_p01, univ_eq, sum_insert (by decide), sum_pair ne02_12, spline01, spline02,
    spline12]
  norm_num

theorem expectedCount_p02 : expectedCount S π p02 = 5 / 12 := by
  unfold expectedCount responsibility
  have hS0 : S 0 = {p01, p02} := rfl
  have hS1 : S 1 = {p12} := rfl
  have hS2 : S 2 = {p01, p12} := rfl
  have hS3 : S 3 = {p01, p02, p12} := rfl
  rw [Fin.sum_univ_four, hS0, hS1, hS2, hS3]
  simp [sum_pair ne01_02, sum_insert (show p01 ∉ ({p02, p12} : Finset _) by decide),
    sum_pair ne02_12, π01, π02, π12, Ne.symm ne01_02, ne02_12]
  norm_num

theorem mStep_p02 : mStep S spline π p02 = 5 / 66 := by
  unfold mStep mapStep pseudoCount
  rw [expectedCount_p02, univ_eq, sum_insert (by decide), sum_pair ne02_12, spline01, spline02,
    spline12]
  norm_num

theorem expectedCount_p12 : expectedCount S π p12 = 26 / 15 := by
  unfold expectedCount responsibility
  have hS0 : S 0 = {p01, p02} := rfl
  have hS1 : S 1 = {p12} := rfl
  have hS2 : S 2 = {p01, p12} := rfl
  have hS3 : S 3 = {p01, p02, p12} := rfl
  rw [Fin.sum_univ_four, hS0, hS1, hS2, hS3]
  simp [sum_pair ne01_12, sum_insert (show p01 ∉ ({p02, p12} : Finset _) by decide),
    sum_pair ne02_12, π01, π02, π12, Ne.symm ne01_12, Ne.symm ne02_12]
  norm_num

theorem mStep_p12 : mStep S spline π p12 = 67 / 165 := by
  unfold mStep mapStep pseudoCount
  rw [expectedCount_p12, univ_eq, sum_insert (by decide), sum_pair ne02_12, spline01, spline02,
    spline12]
  norm_num

/-- Without the pseudo-counts the M-step would give `(37/20) / 4 = 37/80`. -/
theorem mStep_p01_ne : mStep S spline π p01 ≠ 37 / 80 := by
  rw [mStep_p01]
  norm_num

/-! ### Allocation -/

/-- Read `0` is allocated to `p01`: its only posterior exceeding `1/2`. -/
theorem allocate_zero : allocate S π 0 = some p01 := by
  have hex : ∃ p, 1 / 2 < responsibility S π 0 p :=
    ⟨p01, by rw [responsibility_values.1]; norm_num⟩
  rw [allocate, dite_eq_left hex, Option.some_inj]
  have hq := hex.choose_spec
  have hmem : hex.choose ∈ (univ : Finset (BinPair 3)) := mem_univ _
  rw [univ_eq] at hmem
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact h
  · rw [h] at hq
    have hv : responsibility S π 0 p02 = 1 / 4 := by
      rw [responsibility, ite_eq_left (by decide), show S 0 = {p01, p02} from rfl, sum_pair ne01_02,
        π01, π02]
      norm_num
    rw [hv] at hq
    norm_num at hq
  · rw [h] at hq
    rw [responsibility, ite_eq_right (by decide)] at hq
    norm_num at hq

/-- Read `3` has largest posterior exactly `1/2` and is allocated to no bin pair. -/
theorem allocate_three : allocate S π 3 = none := by
  rw [allocate, dite_eq_right_iff]
  intro hex
  exfalso
  obtain ⟨q, hq⟩ := hex
  have hS3 : S 3 = {p01, p02, p12} := rfl
  have hmass : ∑ p ∈ S 3, π p = 1 := by
    rw [hS3, sum_insert (by decide), sum_pair ne02_12, π01, π02, π12]
    norm_num
  have hmem : q ∈ (univ : Finset (BinPair 3)) := mem_univ _
  rw [univ_eq] at hmem
  rw [responsibility, ite_eq_left (by rw [hS3]; exact hmem), hmass, div_one] at hq
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl <;> norm_num [π01, π02, π12] at hq

/-- The allocation theorems on these data: read `2` goes to `p01` and the uni-read `1` to `p12`. -/
example : allocate S π 2 = some p01 := by
  have hmass : 0 < ∑ p ∈ S 2, π p := by
    rw [show S 2 = {p01, p12} from rfl, sum_pair ne01_12, π01, π12]
    norm_num
  rw [allocate_eq_some_iff π_nonneg hmass, responsibility, ite_eq_left (by decide),
    show S 2 = {p01, p12} from rfl, sum_pair ne01_12, π01, π12]
  norm_num

example : allocate S π 1 = some p12 :=
  allocate_of_isUniRead π_nonneg rfl (by rw [π12]; norm_num)

end DomainsTest.Biology.Omics.HiCMultiReadAllocation
