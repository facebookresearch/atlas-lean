/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ChromosomalMovingAverage

open Domains.Biology.Omics.ChromosomalMovingAverage Finset MathlibExt.Probability.FiniteProbability

/-- Five successive chromosome ranks have scores `1, 3, 8, −2, 5`, respectively. -/
private def chromosome : Fin 5 → ℝ := ![1, 3, 8, -2, 5]

-- Odd-width windows are centered; neither endpoint gets a shortened average.
example : ¬FullWindow 5 3 0 ∧ ¬FullWindow 5 3 4 := by decide

example : movingAverage chromosome (show FullWindow 5 3 1 by decide) = 4 ∧
    movingAverage chromosome (show FullWindow 5 3 2 by decide) = 3 ∧
    movingAverage chromosome (show FullWindow 5 3 3 by decide) = 11 / 3 := by
  norm_num [movingAverage_eq_sum_div, Fin.sum_univ_succ, windowIndex, leftRadius, chromosome]

-- The entering gene is −2 and the leaving gene is 1: the profile drops by exactly one.
example : movingAverage chromosome (show FullWindow 5 3 2 by decide) -
    movingAverage chromosome (show FullWindow 5 3 1 by decide) = -1 := by
  rw [movingAverage_slide chromosome (show FullWindow 5 3 1 by decide)]
  norm_num [windowIndex, leftRadius, chromosome]

-- Width four looks one gene left and two right, not the other way round.
example : movingAverage chromosome (show FullWindow 5 4 1 by decide) = 5 / 2 ∧
    movingAverage chromosome (show FullWindow 5 4 2 by decide) = 7 / 2 ∧ ¬FullWindow 5 4 3 := by
  refine ⟨?_, ?_, by decide⟩ <;>
    norm_num [movingAverage_eq_sum_div, Fin.sum_univ_succ, windowIndex, leftRadius, chromosome]

-- First and last admissible centers for width 150 on 151 retained genes.
example : ¬FullWindow 151 150 73 ∧ FullWindow 151 150 74 ∧ FullWindow 151 150 75 ∧
    ¬FullWindow 151 150 76 := by decide

example : movingAverage chromosome (show FullWindow 5 1 4 by decide) = 5 := by
  norm_num [movingAverage_eq_sum_div, Fin.sum_univ_succ, windowIndex, leftRadius, chromosome]

example : (∀ t : Fin 5, ¬FullWindow 5 6 t.val) ∧ ¬FullWindow 5 0 0 := by decide

/-- Two genes over two samples: `false` has values `(7,7)`, `true` has values `(2,6)`. -/
private def reference : Bool → Fin 2 → ℝ
  | false => fun _ ↦ 7
  | true => ![2, 6]

/-- For reference values `(2,6)`, the population variance is `((2 − 4)² + (6 − 4)²) / 2 = 4`. -/
private theorem ref_var : sampleVar (reference true) = 4 := by
  norm_num [sampleVar, sampleMean_eq_sum_div, reference, Fin.sum_univ_succ]

/-- The reference mean of `(2,6)` is `(2 + 6) / 2 = 4`. -/
private theorem ref_mean : sampleMean (reference true) = 4 := by
  norm_num [sampleMean_eq_sum_div, reference, Fin.sum_univ_succ]

/-- With the population divisor `2`, the standard deviation of `(2,6)` is `√4 = 2`. -/
private theorem ref_sd : √(sampleVar (reference true)) = 2 := by
  rw [ref_var]
  norm_num [Real.sqrt_eq_iff_mul_self_eq]

/-- The varying gene `true` is retained since its population variance `4` is positive. -/
private def retained : RetainedGene reference := ⟨true, by rw [ref_var]; norm_num⟩

example : ¬∃ g : RetainedGene reference, g.val = false := by
  rintro ⟨⟨b, hb⟩, rfl⟩
  norm_num [sampleVar, sampleMean_eq_sum_div, reference, Fin.sum_univ_succ] at hb

-- Query expression 8 is two reference standard deviations above the normal mean of 4.
example : zScore reference (fun _ ↦ 8) retained = 2 := by
  norm_num [zScore, retained, ref_mean, ref_sd]

-- The reference observations themselves standardize to -1 and +1, including through the query API.
example : zScore reference (fun g ↦ reference g 0) retained = -1 ∧
    zScore reference (fun g ↦ reference g 1) retained = 1 := by
  change standardize (reference true) 0 = -1 ∧ standardize (reference true) 1 = 1
  simp only [standardize, ref_mean, ref_sd]
  norm_num [reference]

/-- Four equally weighted samples realize the sign pairs `(1,1), (1,−1), (−1,1), (−1,−1)`. -/
private def signs : Fin 4 → Fin 2 → ℝ := ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]]

example : sampleVar (fun r ↦ signs r 0) = 1 ∧ sampleVar (fun r ↦ signs r 1) = 1 ∧
    covariance (fun _ : Fin 4 ↦ 1 / 4) (fun r ↦ signs r 0) (fun r ↦ signs r 1) = 0 ∧
    sampleVar (fun r ↦ movingAverage (signs r) (show FullWindow 2 2 0 by decide)) = 1 / 2 := by
  norm_num [sampleVar, sampleMean_eq_sum_div, covariance, expectation, movingAverage_eq_sum_div,
    Fin.sum_univ_succ, windowIndex, leftRadius, signs]

/-- Each chromosome of length two has one full window of width two, at rank zero: `[0,2)`. -/
private def pairPos (c : Bool) : ProfilePosition (fun _ : Bool ↦ 2) 2 :=
  ⟨c, 0, show FullWindow 2 2 0 by decide⟩

/-- The standardized values are `(1,3)` on chromosome `false` and `(5,7)` on `true`. -/
private def twoChromosomes (c : Bool) : Fin 2 → ℝ := if c then ![5, 7] else ![1, 3]

/-- The two windows have means `(2,6)`; subtracting their joint mean `(2 + 6) / 2 = 4`
gives `(−2,2)`, not the per-chromosome result `(0,0)`. -/
private theorem centered_twoChromosomes : centeredProfile twoChromosomes (pairPos false) = -2 ∧
    centeredProfile twoChromosomes (pairPos true) = 2 := by
  have hall : (univ : Finset (ProfilePosition (fun _ : Bool ↦ 2) 2)) =
      {pairPos false, pairPos true} := by decide
  have hne : pairPos false ≠ pairPos true := by decide
  norm_num [centeredProfile, recenter, expect_eq_sum_div_card, hall, hne, movingAverage_eq_sum_div,
    Fin.sum_univ_succ, pairPos, twoChromosomes, windowIndex, leftRadius]
  change ((1 + 3 : ℝ) / 2 - 4 = -2) ∧ ((5 + 7 : ℝ) / 2 - 4 = 2)
  norm_num

/-- Four genes labeled by a chromosome and one of its two ranks, `0 ≤ i < 2`. -/
private abbrev Rank := (c : Bool) × Fin ((fun _ : Bool ↦ 2) c)

/-- Every test gene has reference values `(2,6)`, mean `4` and variance `4` with divisor `2`. -/
private def panel (_ : Rank) : Fin 2 → ℝ := reference true

/-- All four genes are retained. The gene labeled `(c,i)` occupies rank `i` on `c`. -/
private def geneOrder : Rank ≃ RetainedGene panel where
  toFun g := ⟨g, by change 0 < sampleVar (reference true); rw [ref_var]; norm_num⟩
  invFun g := g.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- The start of gene `(c,i)` is `100 + 800i`; the two coordinates are `100` and `900`
on each chromosome, but the neighboring ranks are just one apart. -/
private def genome : GenomicOrder panel (fun _ : Bool ↦ 2) where
  chrom g := g.1
  start g := 100 + 800 * g.2.val
  order := geneOrder
  chrom_order _ _ := rfl
  start_mono _ _ _ hij := Nat.add_le_add_left (Nat.mul_le_mul_left 800 hij) 100

-- A rank-zero swap across chromosomes cannot certify this chromosome annotation.
example : ¬∃ a : GenomicOrder panel (fun _ : Bool ↦ 2), a.chrom = genome.chrom ∧
    a.order ⟨false, 0⟩ = geneOrder ⟨true, 0⟩ := by
  rintro ⟨a, hc, hx⟩
  have h := a.chrom_order false 0
  rw [hc, hx] at h
  exact Bool.noConfusion h

-- Exchanging ranks 0 and 1 on one chromosome would require the false inequality `900 ≤ 100`.
example : ¬∃ a : GenomicOrder panel (fun _ : Bool ↦ 2), a.start = genome.start ∧
    a.order ⟨false, 0⟩ = geneOrder ⟨false, 1⟩ ∧ a.order ⟨false, 1⟩ = geneOrder ⟨false, 0⟩ := by
  rintro ⟨a, hs, h₀, h₁⟩
  have h := a.start_mono false (show (0 : Fin 2) ≤ 1 by decide)
  change a.start (a.order ⟨false, 0⟩).val ≤ a.start (a.order ⟨false, 1⟩).val at h
  rw [hs, h₀, h₁] at h
  exact (by decide : ¬900 ≤ 100) h

-- Equal coordinates are allowed: the start map can be constant on the same four genes.
example : ∃ a : GenomicOrder panel (fun _ : Bool ↦ 2), a.start = fun _ ↦ 100 :=
  ⟨{ genome with start := fun _ ↦ 100, start_mono := fun _ _ _ _ ↦ le_rfl }, rfl⟩

-- End-to-end: raw expression `4 + 2z` standardizes back to `z` at every ranked gene.
example : let y := fun g : Rank ↦ 4 + 2 * twoChromosomes g.1 g.2
    chromosomalExpressionProfile panel y genome (pairPos false) = -2 ∧
      chromosomalExpressionProfile panel y genome (pairPos true) = 2 := by
  dsimp only
  have he (c : Bool) (i : Fin 2) :
      zScore panel (fun g ↦ 4 + 2 * twoChromosomes g.1 g.2) (genome.order ⟨c, i⟩) =
        twoChromosomes c i := by
    change (4 + 2 * twoChromosomes c i - sampleMean (reference true)) /
      √(sampleVar (reference true)) = _
    rw [ref_mean, ref_sd]
    ring
  simpa only [chromosomalExpressionProfile, he] using centered_twoChromosomes
