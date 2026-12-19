/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.DriveResistanceTransmission
public import Domains.Biology.PopulationGenetics.Selection
import Domains.Biology.PopulationGenetics.Classical.MultiallelicLD
import Mathlib.Tactic.LinearCombination

/-!
# Hitchhiking of resistance at an unlinked locus

A haplotype records the drive allele `A` and the resistance allele `R` by `true` in the
first and second coordinates respectively. Random union gives ordered diploid frequencies
`x z.1 * x z.2`. We distinguish selection on transmitted gametes from elimination of `AA`
zygotes before meiosis. Both use `Selection.select`, on different types.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.DriveResistance

open WantedExt.Biology.DriveResistanceTransmissionWanted
open MathlibExt.Biology.PopulationGenetics Linkage Selection

/-- Distortion in `Aa`: complete in `rr`, absent with one or two copies of `R`. -/
noncomputable def dominantDistortion (j : Fin 3) : ℝ := if j = 0 then 1 / 2 else 0

variable {x : Bool × Bool → ℝ}

-- Relative to free recombination, only the two haplotypes carrying `r` change.
private theorem transmission_eq_recombine (hx : ∑ g, x g = 1) (g : Bool × Bool) :
    let Z : Diploid → ℝ := fun z => x z.1 * x z.2
    transmittedGametes (1 / 2) dominantDistortion Z g = recombine (1 / 2) x g +
      (if g.2 then 0 else if g.1 then genotypeFrequency Z 1 0 / 2
        else -(genotypeFrequency Z 1 0 / 2)) := by
  rw [sum_four] at hx
  have hg := congrArg (x g / 2 * ·) hx
  obtain ⟨a, b⟩ := g
  cases a <;> cases b <;>
    simp only [transmittedGametes, gameteOutput, firstHomologueProbability, dominantDistortion,
      genotypeFrequency, copies, recombine, alleleFreqFst, alleleFreqSnd, Fintype.sum_prod_type,
      Fintype.sum_bool] <;>
    norm_num <;> linear_combination hg

/-- With random union of gametes, free recombination and complete distortion blocked by a
single copy of `R`, the transmitted law is a probability vector. The `a` frequency drops by
half the `Aa rr` frequency and the `R` frequency is unchanged. Disequilibrium is halved and
then reduced by `p_R H_rr / 2`; it is negative exactly for an excess of `aR` gametes.

Source: [R. Gomulkiewicz, M. L. Thies and J. J. Bull, *Evading resistance to gene drives*
(Genetics, 2021, iyaa040, Eqs. (1)–(6) and Appendix Eqs. (18)–(19b),
(22)–(24), (27))][gomulkiewicz2021evading] (not read; unverified). -/
theorem unlinkedTransmission (hx0 : ∀ g, 0 ≤ x g) (hx : ∑ g, x g = 1) :
    let Z : Diploid → ℝ := fun z => x z.1 * x z.2
    let y := transmittedGametes (1 / 2) dominantDistortion Z
    let H := genotypeFrequency Z 1 0
    let pR := alleleFreqSnd x true
    (∀ g, 0 ≤ y g) ∧ (∑ g, y g) = 1 ∧
    alleleFreqFst y false = alleleFreqFst x false - H / 2 ∧
    alleleFreqSnd y true = pR ∧
    linkageDiseq y = linkageDiseq x / 2 - pR * H / 2 ∧
    linkageDiseq y ≤ linkageDiseq x / 2 ∧
    (linkageDiseq y < 0 ↔ alleleFreqFst y false * pR < y (false, true)) := by
  intro Z y H pR
  let r := recombine (1 / 2) x
  have ht (g : Bool × Bool) : y g = r g + (if g.2 then 0 else if g.1 then H / 2 else -(H / 2)) :=
    transmission_eq_recombine hx g
  have hr : alleleFreqSnd r true = pR := alleleFreqSnd_recombine hx _ _
  have hs : ∑ g, y g = 1 := by
    rw [← sum_recombine hx (1 / 2)]
    simp only [sum_four, ht, r]
    norm_num
    ring
  have hR : alleleFreqSnd y true = pR := by
    rw [← hr]
    simp [alleleFreqSnd, ht]
  have hD : linkageDiseq y = linkageDiseq x / 2 - pR * H / 2 := by
    have hd : linkageDiseq r = (1 - 1 / 2) * linkageDiseq x := linkageDiseq_recombine hx _
    simp only [linkageDiseq, ht, alleleFreqSnd, Fintype.sum_bool] at hd hr ⊢
    norm_num
    linear_combination hd - H / 2 * hr
  refine ⟨?_, hs, ?_, hR, hD, ?_, ?_⟩
  · intro g
    apply Finset.sum_nonneg
    intro z _
    refine mul_nonneg (mul_nonneg (hx0 z.1) (hx0 z.2)) ?_
    have hw : firstHomologueProbability dominantDistortion z ∈ Set.Icc (0 : ℝ) 1 := by
      unfold firstHomologueProbability dominantDistortion
      split_ifs <;> norm_num
    have h0 := hw.1
    have h1 := sub_nonneg.mpr hw.2
    unfold gameteOutput
    dsimp only
    positivity
  · rw [← alleleFreqFst_recombine hx (1 / 2) false]
    simp only [alleleFreqFst, Fintype.sum_bool, ht, r]
    norm_num
    ring
  · have hH : 0 ≤ H := by
      apply Finset.sum_nonneg
      intro z _
      exact ite_nonneg (mul_nonneg (hx0 z.1) (hx0 z.2)) le_rfl
    have hp : 0 ≤ pR := Finset.sum_nonneg fun _ _ => hx0 _
    rw [hD]
    exact sub_le_self _ (by positivity)
  · have he : linkageDiseq y = alleleFreqFst y false * pR - y (false, true) := by
      rw [← hR]
      rw [sum_four] at hs
      simp only [linkageDiseq, alleleFreqFst, alleleFreqSnd, Fintype.sum_bool]
      linear_combination -(y (false, true)) * hs
    rw [he, sub_neg]

/-- A gamete has a factor `1 - sA` for `A` and `1 - sR` for `R`, multiplied together. -/
def gameteFitness (sA sR : ℝ) (g : Bool × Bool) : ℝ :=
  (if g.1 then 1 - sA else 1) * (if g.2 then 1 - sR else 1)

/-- Under random mating and free recombination, with complete distortion only in `Aa rr`,
apply multiplicative selection to the transmitted gametes, with costs in `[0,1)`. Write
`pA`, `pR` and `D` for the transmitted frequencies and disequilibrium. Mean fitness is
`w = (1 - pA sA)(1 - pR sR) + D sA sR` in `(0,1]`, and the selected `R` frequency is
`(1 - sR)(pR (1 - pA sA) - D sA) / w`. For costless `R`, `w = 1 - pA sA` and the change
from the original `R` frequency is `-(sA / w) D`: zero for a costless drive, and positive
precisely when `D < 0` for a costly drive.

Source: [R. Gomulkiewicz, M. L. Thies and J. J. Bull, *Evading resistance to gene drives*
(Genetics, 2021, iyaa040, Eqs. (1)–(6) and Appendix Eqs. (18)–(19b),
(22)–(24), (27))][gomulkiewicz2021evading] (not read; unverified). -/
theorem resistanceHitchhiking (hx0 : ∀ g, 0 ≤ x g) (hx : ∑ g, x g = 1)
    {sA sR : ℝ} (hA : sA ∈ Set.Ico (0 : ℝ) 1) (hR : sR ∈ Set.Ico (0 : ℝ) 1) :
    let y := transmittedGametes (1 / 2) dominantDistortion (fun z => x z.1 * x z.2)
    let pA := alleleFreqFst y true
    let pR := alleleFreqSnd y true
    let D := linkageDiseq y
    let w := meanFitness y (gameteFitness sA sR)
    let q := alleleFreqSnd (select y (gameteFitness sA sR)) true
    0 < w ∧ w ≤ 1 ∧
    w = (1 - pA * sA) * (1 - pR * sR) + D * sA * sR ∧
    q = (pR * (1 - sR) * (1 - pA * sA) - D * sA * (1 - sR)) / w ∧
    (sR = 0 → w = 1 - pA * sA ∧ q = alleleFreqSnd x true - sA / w * D ∧
      (0 < sA → (alleleFreqSnd x true < q ↔ D < 0)) ∧
      (sA = 0 → q = alleleFreqSnd x true)) := by
  intro y pA pR D w q
  obtain ⟨hy0, hy, _, htrans, _⟩ := unlinkedTransmission hx0 hx
  change ∀ g, 0 ≤ y g at hy0
  change ∑ g, y g = 1 at hy
  change pR = alleleFreqSnd x true at htrans
  have hw : 0 < w := by
    apply meanFitness_pos hy0 hy
    intro g
    unfold gameteFitness
    apply mul_pos
    · split <;> linarith [hA.2]
    · split <;> linarith [hR.2]
  have hcov : y (true, true) - pA * pR = D :=
    Classical.MultiallelicLD.linkageDiseq_bool hy
  have hm : w = (1 - pA * sA) * (1 - pR * sR) + D * sA * sR := by
    rw [sum_four] at hy
    simp only [w, meanFitness, sum_four, gameteFitness, pA, pR, alleleFreqFst, alleleFreqSnd,
      Fintype.sum_bool] at hcov ⊢
    norm_num
    linear_combination hy + sA * sR * hcov
  have hq : q = (pR * (1 - sR) * (1 - pA * sA) - D * sA * (1 - sR)) / w := by
    unfold q alleleFreqSnd
    rw [Fintype.sum_bool, select, select, ← add_div]
    congr 1
    simp only [pR, alleleFreqSnd, Fintype.sum_bool] at hcov ⊢
    norm_num [gameteFitness]
    linear_combination -sA * (1 - sR) * hcov
  refine ⟨hw, ?_, hm, hq, ?_⟩
  · refine le_trans ?_ hy.le
    apply Finset.sum_le_sum
    intro g _
    apply mul_le_of_le_one_right (hy0 g)
    unfold gameteFitness
    refine (mul_le_of_le_one_left ?_ ?_).trans ?_
    · split <;> linarith [hR.2]
    · split <;> linarith [hA.1]
    · split <;> linarith [hR.1]
  · intro hs
    simp only [hs, mul_zero, sub_zero, mul_one, add_zero] at hm hq
    have hchange : q = alleleFreqSnd x true - sA / w * D := by
      rw [hq, ← hm, ← htrans, sub_div, mul_div_cancel_right₀ _ hw.ne']
      ring
    refine ⟨hm, hchange, ?_, ?_⟩
    · intro hpos
      rw [hchange, lt_sub_comm, sub_self]
      simpa only [mul_zero] using
        (mul_lt_mul_iff_right₀ (b := D) (c := 0) (div_pos hpos hw))
    · intro hz
      simp [hchange, hz]

/-- Viability when exactly the `AA` zygotes die before meiosis. -/
def lethalViability (z : Diploid) : ℝ := if z.1.1 ∧ z.2.1 then 0 else 1

/-- Random union followed by removal of `AA` zygotes leaves a fraction `w = 1 - p_A²`.
Whenever there are survivors (exactly when `p_A < 1`), their `R` frequency is
`p_R - D p_A / w`. Free recombination with complete distortion only in `Aa rr` transmits
this frequency unchanged, so `R` gains precisely for negative initial disequilibrium.
At fixation of `A` there is no population on which to condition.

Source: [R. Gomulkiewicz, M. L. Thies and J. J. Bull, *Evading resistance to gene drives*
(Genetics, 2021, iyaa040, Eqs. (1)–(6) and Appendix Eqs. (18)–(19b),
(22)–(24), (27))][gomulkiewicz2021evading] (not read; unverified). -/
theorem lethalHitchhiking (hx0 : ∀ g, 0 ≤ x g) (hx : ∑ g, x g = 1) :
    let Z : Diploid → ℝ := fun z => x z.1 * x z.2
    let pA := alleleFreqFst x true
    let pR := alleleFreqSnd x true
    let w := meanFitness Z lethalViability
    let survivors := select Z lethalViability
    let q := alleleFreqSnd (parentalGametes survivors) true
    let qStar := alleleFreqSnd (transmittedGametes (1 / 2) dominantDistortion survivors) true
    w = 1 - pA ^ 2 ∧ (0 < w ↔ pA < 1) ∧
    (0 < w → q = pR - linkageDiseq x * pA / w ∧ qStar = q ∧
      (pR < qStar ↔ linkageDiseq x < 0)) := by
  intro Z pA pR w survivors q qStar
  have hA : 0 ≤ pA := Finset.sum_nonneg fun _ _ => hx0 _
  have hm : w = 1 - pA ^ 2 := by
    calc
      w = (∑ g, x g) ^ 2 - pA ^ 2 := by
        simp only [w, meanFitness, Z, lethalViability, pA, alleleFreqFst,
          Fintype.sum_prod_type, Fintype.sum_bool]
        norm_num
        ring
      _ = _ := by rw [hx, one_pow]
  refine ⟨hm, ?_, ?_⟩
  · rw [hm, show 1 - pA ^ 2 = (1 + pA) * (1 - pA) by ring,
      mul_pos_iff_of_pos_left (by linarith : 0 < 1 + pA), sub_pos]
  intro hw
  have hcov : x (true, true) - pA * pR = linkageDiseq x :=
    Classical.MultiallelicLD.linkageDiseq_bool hx
  have hq : q = pR - linkageDiseq x * pA / w := by
    calc
      q = (pR - pA * x (true, true)) / w := by
        rw [sum_four] at hx
        simp only [q, parentalGametes, survivors, select, Z, lethalViability, pR, pA,
          alleleFreqFst, alleleFreqSnd, Fintype.sum_prod_type, Fintype.sum_bool]
        norm_num
        linear_combination (x (true, true) + x (false, true)) / w * hx
      _ = _ := by
        apply (div_eq_iff hw.ne').2
        rw [sub_mul, div_mul_cancel₀ _ hw.ne', hm, ← hcov]
        ring
  have ht : qStar = q := by
    have hs : ∀ z, 0 ≤ survivors z := by
      intro z
      apply div_nonneg _ hw.le
      refine mul_nonneg (mul_nonneg (hx0 z.1) (hx0 z.2)) ?_
      unfold lethalViability
      split <;> norm_num
    have hδ : ∀ j, dominantDistortion j ∈ Set.Icc (0 : ℝ) (1 / 2) := by
      intro j
      unfold dominantDistortion
      split <;> norm_num
    exact (transmissionIdentities survivors hs (sum_select hw.ne') (1 / 2) (by norm_num)
      le_rfl dominantDistortion (fun j => (hδ j).1) (fun j => (hδ j).2)).2.2.2.2.2.1
      (by norm_num [dominantDistortion])
  refine ⟨hq, ht, ?_⟩
  rw [ht, hq, lt_sub_comm, sub_self, div_lt_iff₀ hw, zero_mul]
  rcases hA.eq_or_lt with h | h
  · rw [← h, zero_mul, sub_zero] at hcov
    rw [← h, mul_zero, ← hcov]
    simp [not_lt.mpr (hx0 _)]
  · simpa only [zero_mul] using (mul_lt_mul_iff_left₀ (b := linkageDiseq x) (c := 0) h)

end Domains.Biology.PopulationGenetics.DriveResistance
