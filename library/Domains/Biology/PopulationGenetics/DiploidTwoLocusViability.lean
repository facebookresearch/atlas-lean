/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.DriveResistanceTransmission
public import Domains.Biology.PopulationGenetics.Selection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diploid two-locus viability selection followed by meiosis

Gametes are pairs of alleles, with `true` denoting `A` or `B` at its locus.
`transmittedGametes` with zero segregation distortion models Mendelian meiosis.
Its input here is the law of ordered genotypes among surviving adults.
-/

namespace Domains.Biology.PopulationGenetics

open MathlibExt.Biology.PopulationGenetics Linkage Selection
open WantedExt.Biology.DriveResistanceTransmissionWanted

private lemma fair_choice (z : Diploid) : firstHomologueProbability 0 z = 1 / 2 := by
  simp [firstHomologueProbability]

private lemma meiosis_recursion (x : Bool × Bool → ℝ) (w : Bool × Bool → Bool × Bool → ℝ)
    (r γ : ℝ) (hs : ∀ i j, w i j = w j i) (hc : w (true, true) (false, false) = γ)
    (ht : w (true, false) (false, true) = γ) (g : Bool × Bool) :
    transmittedGametes r 0 (fun z => x z.1 * x z.2 * w z.1 z.2 / diploidMeanFitness x w) g =
      (x g * marginalFitness x w g - (if g.1 = g.2 then 1 else -1) * r * γ * linkageDiseq x) /
        diploidMeanFitness x w := by
  have hc' := (hs _ _).trans hc
  have ht' := (hs _ _).trans ht
  obtain ⟨a, b⟩ := g
  cases a <;> cases b <;>
    simp only [transmittedGametes, gameteOutput, fair_choice, marginalFitness, linkageDiseq,
      Fintype.sum_prod_type, Fintype.sum_bool, hc, hc', ht, ht'] <;>
    norm_num <;> ring

/-- **Diploid two-locus viability selection followed by meiosis.** Order gametes as
$AB,Ab,aB,ab$. Let $x$ be a probability vector, $w_{ij}=w_{ji}≥0$ the viabilities with
$w_{14}=w_{23}=γ$, and $0≤r≤1/2$ the recombination fraction. Put $w_i=∑_j w_{ij}x_j$,
$\bar w=∑_i x_iw_i>0$, $D=x_1x_4-x_2x_3$ and $e=(1,-1,-1,1)$. Random mating and selection
produce ordered adults with frequencies $x_ix_jw_{ij}/\bar w$. Meiosis chooses a homologue
uniformly at the first locus and switches homologues with probability $r$ at the second.
The resulting gamete frequencies form a probability vector with
$x'_i=(x_iw_i-e_i rγD)/\bar w$. If all $w_{ij}$ equal one constant $c>0$, then
$x'_i=x_i-e_i rD$. At $r=0$ this is four-allele selection $x'_i=x_iw_i/\bar w$.
For some admissible parameters, applying haploid recombination to those selected marginals
instead gives a different vector. All conclusions are derived here.

Source: [R. C. Lewontin and K. Kojima, *The evolutionary dynamics of complex polymorphisms*
(Evolution 14, 1960, pp. 458–472)][lewontinKojima1960] (not read; unverified). -/
public theorem diploidTwoLocusViability :
    let admissible := fun (x : Bool × Bool → ℝ) (w : Bool × Bool → Bool × Bool → ℝ) (γ r : ℝ) =>
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j = w j i) ∧
      w (true, true) (false, false) = γ ∧ w (true, false) (false, true) = γ ∧
      0 ≤ r ∧ r ≤ 1 / 2 ∧ 0 < diploidMeanFitness x w
    let update := fun (x : Bool × Bool → ℝ) (w : Bool × Bool → Bool × Bool → ℝ) (r : ℝ) =>
      transmittedGametes r 0 (fun z => x z.1 * x z.2 * w z.1 z.2 / diploidMeanFitness x w)
    (∀ x w γ r, admissible x w γ r →
      (∀ g, update x w r g = (x g * (∑ j, w g j * x j) -
        (if g.1 = g.2 then 1 else -1) * r * γ * linkageDiseq x) / diploidMeanFitness x w) ∧
      (∀ g, 0 ≤ update x w r g) ∧ (∑ g, update x w r g) = 1 ∧
      ((∃ c : ℝ, 0 < c ∧ ∀ i j, w i j = c) → ∀ g,
        update x w r g = x g - (if g.1 = g.2 then 1 else -1) * r * linkageDiseq x) ∧
      (r = 0 → update x w r = diploidSelect x w)) ∧
    (∃ x w γ r, admissible x w γ r ∧ update x w r ≠ recombine r (diploidSelect x w)) := by
  intro admissible update
  constructor
  · rintro x w γ r ⟨hx, hsum, hw, hs, hc, ht, hr, hr', hm⟩
    have formula := meiosis_recursion x w r γ hs hc ht
    refine ⟨fun g => ?_, fun g => ?_, ?_, ?_, ?_⟩
    · rw [← marginalFitness_of_symm hs]
      exact formula g
    · apply Finset.sum_nonneg
      intro z _
      refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hx _) (hx _)) (hw _ _)) hm.le) ?_
      have : 0 ≤ 1 - r := sub_nonneg.mpr (hr'.trans (by norm_num))
      simp only [gameteOutput, fair_choice]
      positivity
    · rw [← sum_diploidSelect hm.ne']
      simp only [update, sum_four, formula, diploidSelect]
      norm_num
      ring
    · rintro ⟨c, hc0, hconst⟩ g
      have hm' : diploidMeanFitness x w = c := by
        simp only [diploidMeanFitness, hconst, ← Finset.sum_mul, ← Finset.mul_sum, hsum, one_mul]
      have hg : marginalFitness x w g = c := by
        rw [marginalFitness_of_symm hs]
        simp only [hconst, ← Finset.mul_sum, hsum, mul_one]
      rw [show update x w r g = _ from formula g, hg, hm', ← hc, hconst]
      field_simp
    · intro hr0
      funext g
      rw [show update x w r g = _ from formula g, hr0]
      simp [diploidSelect]
  · let x : Bool × Bool → ℝ := fun _ => 1 / 4
    let w : Bool × Bool → Bool × Bool → ℝ := fun i j =>
      if i = (true, true) ∧ j = (true, true) then 2 else 1
    have hs : ∀ i j, w i j = w j i := by intro i j; simp only [w, and_comm]
    have hc : w (true, true) (false, false) = 1 := by norm_num [w]
    have ht : w (true, false) (false, true) = 1 := by norm_num [w]
    have hm : diploidMeanFitness x w = 17 / 16 := by norm_num [diploidMeanFitness, sum_four, x, w]
    refine ⟨x, w, 1, 1 / 2, ⟨?_, ?_, ?_, hs, hc, ht, by norm_num, le_rfl, by rw [hm]; norm_num⟩,
      ?_⟩
    · intro i; norm_num [x]
    · norm_num [sum_four, x]
    · intro i j; unfold w; split <;> norm_num
    · have actual : update x w (1 / 2) (true, true) = 5 / 17 := by
        unfold update
        rw [meiosis_recursion x w _ 1 hs hc ht, hm]
        norm_num [marginalFitness, sum_four, linkageDiseq, x, w]
      have other : recombine (1 / 2) (diploidSelect x w) (true, true) = 83 / 289 := by
        rw [recombine_eq_sub (sum_diploidSelect (by rw [hm]; norm_num))]
        simp only [linkageDiseq, diploidSelect, hm]
        norm_num [marginalFitness, sum_four, x, w]
      intro heq
      rw [heq, other] at actual
      norm_num at actual

end Domains.Biology.PopulationGenetics
