/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AssociationTests.BestSNPGeneScore
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Tests for `Domains.Biology.StatisticalGenetics.AssociationTests.BestSNPGeneScore`

* SNP assignment with MAGENTA's margins (110 kb upstream, 40 kb downstream, positions in kb): the
  same SNPs fall in the extended boundaries of a gene on one strand and not on the other.
* A gene with three SNPs of p-values `0.3`, `0.01` and `0.5`: its best-SNP p-value is `0.01`, its
  Šidák gene p-value is `1 - 0.99³ = 0.029701`, and its modified Šidák gene p-value is
  `1 - 0.99² = 0.0199`, between the two.
* With no gene property the corrected z-score is the best-SNP z-score, and the corrected gene
  p-value is the best-SNP p-value.
* With one constant gene property the corrected z-score of each of two genes is its best-SNP
  z-score minus the mean of the two, and the corrected z-scores sum to zero.
* A non-vacuity witness for the null-law theorems: the coordinates of the product of three
  uniform laws on `[0, 1]`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open Domains.Biology.StatisticalGenetics.BestSNPGeneScore
open Cslib.MachineLearning.LeastSquares MathlibExt.Probability.Statistics.MultipleTesting

namespace DomainsTest.Biology.StatisticalGenetics.BestSNPGeneScore

/-! ### SNP assignment -/

/-- Three SNPs: two on chromosome `1`, at `-5` kb and `245` kb, and one on chromosome `2`. -/
def snpChrom : Fin 3 → ℕ := ![1, 1, 2]

/-- The positions of the three SNPs, in kilobases. -/
noncomputable def snpPos : Fin 3 → ℝ := ![-5, 245, 150]

/-- A gene of chromosome `1` transcribed towards increasing positions, from `100` kb to `200` kb,
gets the SNPs from `-10` kb to `240` kb: only the first SNP. -/
example :
    extendedGeneSNPs Finset.univ snpChrom snpPos (fun _ : Unit => 1) (fun _ => true)
      (fun _ => 100) (fun _ => 200) 110 40 () = {0} := by
  ext i
  fin_cases i <;> norm_num [extendedGeneSNPs, snpChrom, snpPos]

/-- The same span transcribed towards decreasing positions, starting at `200` kb and ending at
`100` kb, gets the SNPs from `60` kb to `310` kb: only the second SNP. -/
example :
    extendedGeneSNPs Finset.univ snpChrom snpPos (fun _ : Unit => 1) (fun _ => false)
      (fun _ => 200) (fun _ => 100) 110 40 () = {1} := by
  ext i
  fin_cases i <;> norm_num [extendedGeneSNPs, snpChrom, snpPos]

/-! ### A gene with three SNPs -/

/-- The SNP p-values `0.3`, `0.01` and `0.5`. -/
noncomputable def p3 : Fin 3 → ℝ := ![3 / 10, 1 / 100, 1 / 2]

/-- One gene, assigned the three SNPs. -/
def I3 : Unit → Finset (Fin 3) := fun _ => Finset.univ

theorem I3_nonempty : (I3 ()).Nonempty := Finset.univ_nonempty

theorem bestSNPPValue_p3 : bestSNPPValue I3 p3 () I3_nonempty = 1 / 100 := by
  apply le_antisymm
  · exact (Finset.inf'_le p3 (Finset.mem_univ 1)).trans_eq (by norm_num [p3])
  · refine Finset.le_inf' _ _ fun i _ => ?_
    fin_cases i <;> norm_num [p3]

example : sidakPValue I3 p3 () I3_nonempty = 29701 / 1000000 := by
  rw [sidakPValue, bestSNPPValue_p3, sidakCorrection]
  norm_num [I3]

example : modifiedSidakPValue I3 p3 () I3_nonempty = 199 / 10000 := by
  rw [modifiedSidakPValue, bestSNPPValue_p3]
  have h : (((I3 ()).card : ℝ) + 1) / 2 = ((2 : ℕ) : ℝ) := by norm_num [I3]
  rw [h, Real.rpow_natCast]
  norm_num

example :
    bestSNPPValue I3 p3 () I3_nonempty ≤ modifiedSidakPValue I3 p3 () I3_nonempty ∧
      modifiedSidakPValue I3 p3 () I3_nonempty ≤ sidakPValue I3 p3 () I3_nonempty := by
  have hp : bestSNPPValue I3 p3 () I3_nonempty ∈ Set.Icc (0 : ℝ) 1 := by
    rw [bestSNPPValue_p3]
    norm_num
  exact ⟨bestSNPPValue_le_modifiedSidakPValue _ _ _ _ hp,
    modifiedSidakPValue_le_sidakPValue _ _ _ _ hp⟩

/-! ### The regression with no gene property -/

/-- Two genes, both assigned the three SNPs. -/
def I2 : Fin 2 → Finset (Fin 3) := fun _ => Finset.univ

theorem I2_nonempty (g : Fin 2) : (I2 g).Nonempty := Finset.univ_nonempty

/-- With no gene property, every coefficient vector minimizes the residual sum of squares, so the
corrected z-score is the best-SNP z-score. -/
theorem correctedZScore_noProperty (V : Matrix (Fin 2) (Fin 0) ℝ) (g : Fin 2) :
    correctedZScore I2 I2_nonempty p3 V g = bestSNPZScore I2 p3 g (I2_nonempty g) := by
  have hβ : (0 : Fin 0 → ℝ) ∈ rssMinimizers V (fun g => bestSNPZScore I2 p3 g (I2_nonempty g)) :=
    fun θ => le_of_eq (by simp [rss, Subsingleton.elim θ 0])
  rw [correctedZScore_eq_of_mem_rssMinimizers I2 I2_nonempty p3 V hβ g, mulVec_zero,
    Pi.zero_apply, sub_zero]

/-- With no gene property, the corrected gene p-value is the best-SNP p-value `0.01`. -/
example (V : Matrix (Fin 2) (Fin 0) ℝ) (g : Fin 2) :
    correctedPValue I2 I2_nonempty p3 V g = 1 / 100 := by
  have hbest : bestSNPPValue I2 p3 g (I2_nonempty g) = 1 / 100 := bestSNPPValue_p3
  rw [correctedPValue, correctedZScore_noProperty, one_sub_cdf_bestSNPZScore _ _ _ _
    (by rw [hbest]; norm_num), hbest]

/-! ### The regression on one constant property -/

/-- One gene property, equal to `1` for both genes. -/
def constantProperty : Matrix (Fin 2) (Fin 1) ℝ := fun _ _ => 1

/-- With one constant property the regression fits the mean of the best-SNP z-scores, so the
corrected z-score of a gene is its best-SNP z-score minus the mean of the two. -/
example (I : Fin 2 → Finset (Fin 3)) (hI : ∀ g, (I g).Nonempty) (g : Fin 2) :
    correctedZScore I hI p3 constantProperty g = bestSNPZScore I p3 g (hI g) -
      (bestSNPZScore I p3 0 (hI 0) + bestSNPZScore I p3 1 (hI 1)) / 2 := by
  have hβ : (fun _ : Fin 1 => (bestSNPZScore I p3 0 (hI 0) + bestSNPZScore I p3 1 (hI 1)) / 2) ∈
      rssMinimizers constantProperty (fun g => bestSNPZScore I p3 g (hI g)) :=
    (rss_le_iff_normal _ _ _).2 (by
      ext r
      simp only [constantProperty, mulVec, dotProduct, transpose_apply, Fin.sum_univ_two,
        Finset.univ_unique, Finset.sum_singleton, one_mul]
      ring)
  rw [correctedZScore_eq_of_mem_rssMinimizers I hI p3 constantProperty hβ g]
  simp [constantProperty, mulVec, dotProduct]

/-- With one constant property the corrected z-scores are orthogonal to it: they sum to zero. -/
example (I : Fin 2 → Finset (Fin 3)) (hI : ∀ g, (I g).Nonempty) :
    correctedZScore I hI p3 constantProperty 0 + correctedZScore I hI p3 constantProperty 1 =
      0 := by
  simpa [constantProperty, Fin.sum_univ_two] using
    sum_mul_correctedZScore_eq_zero I hI p3 constantProperty 0

/-! ### A non-vacuity witness for the null laws -/

/-- The uniform law on `[0, 1]` is a probability measure. -/
instance instIsProbabilityMeasureUniformIcc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- The product of three uniform laws on `[0, 1]`: the SNP p-values are the coordinates. -/
noncomputable abbrev uniformCube : Measure (Fin 3 → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)

theorem iIndepFun_coordinates :
    iIndepFun (fun i : I3 () => fun ω : Fin 3 → ℝ => ω i) uniformCube :=
  (iIndepFun_pi (X := fun _ (x : ℝ) => x) fun _ => measurable_id.aemeasurable).precomp
    Subtype.val_injective

theorem hasLaw_coordinate (i : Fin 3) :
    HasLaw (fun ω : Fin 3 → ℝ => ω i) (volume.restrict (Set.Icc (0 : ℝ) 1)) uniformCube :=
  (measurePreserving_eval (fun _ : Fin 3 => volume.restrict (Set.Icc (0 : ℝ) 1)) i).hasLaw

/-- Under the product of three uniform laws, the best-SNP p-value of the gene is at most `0.1`
with probability `1 - 0.9³ = 0.271`. -/
example :
    uniformCube {ω | bestSNPPValue I3 (fun i => ω i) () I3_nonempty ≤ 1 / 10} =
      ENNReal.ofReal (271 / 1000) := by
  rw [measure_bestSNPPValue_le I3 () I3_nonempty iIndepFun_coordinates
    (fun i _ => hasLaw_coordinate i) ⟨by norm_num, by norm_num⟩]
  norm_num [I3]

/-- Under the product of three uniform laws, the Šidák gene p-value is uniform on `[0, 1]`. -/
example :
    HasLaw (fun ω : Fin 3 → ℝ => sidakPValue I3 (fun i => ω i) () I3_nonempty)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) uniformCube :=
  hasLaw_sidakPValue I3 () I3_nonempty iIndepFun_coordinates fun i _ => hasLaw_coordinate i

end DomainsTest.Biology.StatisticalGenetics.BestSNPGeneScore
