/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.SiteAlleleFrequency
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Likelihood of the sample allele count

Condition the joint genotype and read law on the total reference dosage. The coefficients of
successive products give the rows of a dynamic program for the conditional read likelihood.
-/

@[expose] public section

namespace CountLikelihood

open MeasureTheory ProbabilityTheory Finset Polynomial
open WantedExt.Biology.SiteAlleleFrequencyWanted WantedExt.Biology.GenotypeLikelihoodWanted
open scoped ENNReal unitInterval

variable {n : ℕ}

/-- Generating polynomial for the first `j` samples, with dosage likelihoods `L` and ploidies
`m`. Each dosage is weighted by its number of choices of reference chromosomes. -/
noncomputable def partialProduct (m : Fin n → ℕ) (L : Fin n → ℕ → ℝ) (j : ℕ) : ℝ[X] :=
  ∏ i ∈ univ.filter (fun i : Fin n => i.val < j),
    ∑ g ∈ range (m i + 1), C ((Nat.choose (m i) g : ℝ) * L i g) * X^g

/-- Unnormalized likelihood at total reference dosage `a` in the first `j` samples. -/
noncomputable def cell (m : Fin n → ℕ) (L : Fin n → ℕ → ℝ) (j a : ℕ) :=
  (partialProduct m L j).coeff a

/-- Summand visits when filling every row up to the total ploidy, with the per-sample
likelihoods and binomial coefficients tabulated. -/
def steps (m : Fin n → ℕ) := ∑ i, ((∑ j, m j) + 1) * (m i + 1)

private lemma joint_probability (m k : Fin n → ℕ) (ε : ∀ i, Fin (k i) → unitInterval)
    (hm : ∀ i, 1 ≤ m i) (g : Fin n → ℕ) : IsProbabilityMeasure (jointReadLaw n m g k ε) := by
  have : ∀ i, IsProbabilityMeasure (readLaw (m i) (g i) (k i) (ε i)) := by
    intro i
    have h : (m i : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hm i)
    have : IsProbabilityMeasure (Measure.uniformOfFinset (univ : Finset (Fin (m i)))) :=
      ⟨by simp [Measure.uniformOfFinset_apply, ENNReal.div_self, h]⟩
    unfold readLaw
    infer_instance
  unfold jointReadLaw
  infer_instance

private lemma outside_box {m g : Fin n → ℕ}
    (h : g ∉ Fintype.piFinset (fun i => range (m i + 1))) : ∃ i, m i < g i := by
  simpa only [Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff, not_forall, not_le] using h

-- On a count fiber all genotypes have the same allele-frequency factor, even at the endpoints.
private lemma fiber_mass (m k : Fin n → ℕ) (ε : ∀ i, Fin (k i) → unitInterval)
    (hm : ∀ i, 1 ≤ m i) (a : ℕ) (ψ : unitInterval)
    (A : Set ((Fin n → ℕ) × ((i : Fin n) → Fin (k i) → Bool))) :
    let B := {x : (Fin n → ℕ) × ((i : Fin n) → Fin (k i) → Bool) | ∑ i, x.1 i = a}
    let G := Fintype.piFinset (fun i => range (m i + 1))
    (genotypeReadLaw n m k ε ψ).real (B ∩ A) =
      (∑ g ∈ G with ∑ i, g i = a, (∏ i, (Nat.choose (m i) (g i) : ℝ)) *
        (jointReadLaw n m g k ε).real {r | (g, r) ∈ A}) *
      ((ψ : ℝ) ^ a * (1 - (ψ : ℝ)) ^ ((∑ i, m i) - a)) := by
  intro B G
  have hBA : MeasurableSet (B ∩ A) := (Set.to_countable _).measurableSet
  have : ∀ g, IsProbabilityMeasure (jointReadLaw n m g k ε) := joint_probability m k ε hm
  rw [measureReal_def, genotypeReadLaw, Measure.bind_apply hBA Measurable.of_discrete.aemeasurable,
    lintegral_countable', tsum_eq_sum (s := G), ENNReal.toReal_sum, sum_mul, sum_filter]
  · refine sum_congr rfl fun g hg => ?_
    rw [Measure.map_apply measurable_prodMk_left hBA, Measure.pi_singleton, ENNReal.toReal_mul,
      ENNReal.toReal_prod]
    by_cases h : ∑ i, g i = a
    · have hpre : (fun r => (g, r)) ⁻¹' (B ∩ A) = {r | (g, r) ∈ A} := by
        ext r
        simp [B, h]
      have hle : ∀ i ∈ univ, g i ≤ m i := fun i _ =>
        Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp hg i))
      simp only [hpre, ← measureReal_def, binomial_real_singleton, prod_mul_distrib,
        prod_pow_eq_pow_sum, sum_tsub_distrib univ hle, h]
      ac_rfl
    · have hpre : (fun r => (g, r)) ⁻¹' (B ∩ A) = ∅ := by
        ext r
        simp [B, h]
      simp [hpre, h]
  · intro g _
    rw [Measure.map_apply measurable_prodMk_left hBA]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  · intro g hg
    obtain ⟨i, hi⟩ := outside_box hg
    rw [Measure.pi_singleton, prod_eq_zero (mem_univ i), mul_zero]
    simp [binomial_singleton, Nat.choose_eq_zero_of_lt hi]

private lemma above_support (m : Fin n → ℕ) (L : Fin n → ℕ → ℝ) (j a : ℕ)
    (h : (∑ i ∈ univ.filter (fun i : Fin n => i.val < j), m i) < a) : cell m L j a = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt ((natDegree_prod_le _ _).trans ?_) h
  refine sum_le_sum fun i _ => natDegree_sum_le_of_forall_le _ _ fun g hg => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hg))

private lemma next_row (m : Fin n → ℕ) (L : Fin n → ℕ → ℝ) (j : Fin n) (a : ℕ) :
    cell m L (j.val + 1) a = ∑ g ∈ range (m j + 1),
      if g ≤ a then cell m L j.val (a - g) * (Nat.choose (m j) g : ℝ) * L j g else 0 := by
  have h : univ.filter (fun i : Fin n => i.val < j.val + 1) =
      insert j (univ.filter (fun i : Fin n => i.val < j.val)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, ← Fin.val_inj]
    omega
  unfold cell partialProduct
  rw [h, prod_insert (by simp), mul_comm, mul_sum, finsetSum_coeff]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_assoc, coeff_mul_X_pow', coeff_mul_C, mul_assoc]

private lemma work_bound (m : Fin n → ℕ) (hn : 0 < n) (hm : ∀ i, 1 ≤ m i)
    (D : ℕ) (hD : ∀ i, m i ≤ D) : steps m ≤ 4 * (∑ i, m i) * D * n := by
  have hM : 1 ≤ ∑ i, m i :=
    (hm ⟨0, hn⟩).trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _))
  calc
    steps m ≤ ∑ _i : Fin n, 2 * (∑ j, m j) * (2 * D) := by
      refine sum_le_sum fun i _ => Nat.mul_le_mul (by omega) ?_
      have := hm i
      have := hD i
      omega
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm n,
        mul_mul_mul_comm 2 _ 2, ← mul_assoc (2 * 2), show (2 : ℕ) * 2 = 4 from rfl]

private lemma all_samples : univ.filter (fun i : Fin n => i.val < n) = univ :=
  filter_true_of_mem fun i _ => i.isLt

private lemma last_row (m : Fin n → ℕ) (L : Fin n → ℕ → ℝ) (a : ℕ) :
    cell m L n a =
      ∑ g ∈ Fintype.piFinset (fun i => range (m i + 1)) with ∑ i, g i = a,
        ∏ i, (Nat.choose (m i) (g i) : ℝ) * L i (g i) := by
  rw [cell, partialProduct, all_samples, prod_univ_sum, finsetSum_coeff, sum_filter]
  refine sum_congr rfl fun g _ => ?_
  rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, coeff_C_mul_X_pow]
  simp only [eq_comm (a := a)]

-- Turning off the read weights gives the normalizing coefficient by the binomial theorem.
private lemma normalization (m : Fin n → ℕ) (a : ℕ) :
    (∑ g ∈ Fintype.piFinset (fun i => range (m i + 1)) with ∑ i, g i = a,
      ∏ i, (Nat.choose (m i) (g i) : ℝ)) = (∑ i, m i).choose a := by
  have h : partialProduct m (fun _ _ => 1) n = (X + 1 : ℝ[X]) ^ (∑ i, m i) := by
    rw [partialProduct, all_samples, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [add_pow]
    refine sum_congr rfl fun g _ => ?_
    rw [mul_one, C_eq_natCast, one_pow, mul_one, mul_comm]
  simpa only [cell, h, coeff_X_add_one_pow, mul_one] using (last_row m (fun _ _ => 1) a).symm

/-- For `n > 0` samples with positive ploidies and independent binomial dosages, sample `i`
has `l i ≤ k i` reference calls first among `k i` ordered reads. The allele-count table starts
at unit mass at zero, vanishes above each prefix ploidy, and updates by a guarded convolution.
For total ploidy `M` and any upper bound `D` on ploidy, the padded table takes at most `4 M D n`
summand visits, each with constant arithmetic work given the dosage likelihoods and tabulated
binomial coefficients.

The final entry at `a ≤ M` is the sum over genotypes of total dosage `a` of the products of
binomial coefficients and read likelihoods. Whenever that total has positive probability,
the conditional genotype mass is the product of binomial coefficients divided by `M.choose a`
on the fiber and zero elsewhere. The conditional read likelihood is the final entry divided
by the same denominator. Neither conditional probability depends on the allele frequency.

Source: H. Li, *A statistical framework for SNP calling, mutation discovery, association mapping
and population genetical parameter estimation from sequencing data*, Bioinformatics 27 (2011),
2987–2993. <https://doi.org/10.1093/bioinformatics/btr509> (PMCID: PMC3198575)
Sections 2.3.5–2.3.6, Equations (13)–(19) (not read; unverified). -/
theorem likelihood (m k l : Fin n → ℕ) (ε : ∀ i, Fin (k i) → unitInterval) :
  0 < n → (∀ i, 1 ≤ m i) → (∀ i, l i ≤ k i) →
  let M := ∑ i, m i
  let readout := fun i => orderedReads (k i) (l i)
  let L := fun i g => (readLaw (m i) g (k i) (ε i)).real {readout i}
  let z := cell m L
  let G := Fintype.piFinset (fun i => range (m i + 1))
  (∀ a, z 0 a = if a = 0 then 1 else 0) ∧
  (∀ j a, (∑ i ∈ univ.filter (fun i : Fin n => i.val < j), m i) < a → z j a = 0) ∧
  (∀ j : Fin n, ∀ a, z (j.val+1) a = ∑ g ∈ range (m j + 1),
    if g ≤ a then z j.val (a-g) * (Nat.choose (m j) g : ℝ) * L j g else 0) ∧
  (∀ D : ℕ, (∀ i, m i ≤ D) → steps m ≤ 4*M*D*n) ∧
  ∀ a ≤ M, (z n a = ∑ g ∈ G with ∑ i, g i = a, ∏ i, (Nat.choose (m i) (g i) : ℝ) * L i (g i)) ∧
  ∀ ψ : unitInterval,
    let P := genotypeReadLaw n m k ε ψ
    let B := {x : (Fin n → ℕ) × ((i : Fin n) → Fin (k i) → Bool) | ∑ i, x.1 i = a}
    0 < P B → (∀ g, (cond P B).real {x | x.1 = g} =
      if ∑ i, g i = a then (∏ i, (Nat.choose (m i) (g i) : ℝ)) / M.choose a else 0) ∧
      (cond P B).real {x | x.2 = readout} = z n a / M.choose a := by
  intro hn hm _ M readout L z G
  refine ⟨?_, above_support m L, next_row m L, work_bound m hn hm, fun a _ =>
    ⟨last_row m L a, ?_⟩⟩
  · intro a
    simp [z, cell, partialProduct, coeff_one]
  intro ψ P B hB
  have : ∀ g, IsProbabilityMeasure (jointReadLaw n m g k ε) := joint_probability m k ε hm
  have : IsProbabilityMeasure P := by
    apply isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    exact ae_of_all _ fun g => by infer_instance
  let q := (ψ : ℝ) ^ a * (1 - (ψ : ℝ)) ^ (M - a)
  have hmass : P.real B = (M.choose a : ℝ) * q := by
    simpa only [Set.inter_univ, Set.mem_univ, Set.ofPred_true, probReal_univ, mul_one,
      normalization] using fiber_mass m k ε hm a ψ Set.univ
  have hq : q ≠ 0 := right_ne_zero_of_mul (a := (M.choose a : ℝ))
    (hmass ▸ (measureReal_ne_zero_iff (measure_ne_top P B)).mpr hB.ne')
  have conditional (A : Set ((Fin n → ℕ) × ((i : Fin n) → Fin (k i) → Bool))) :
      (cond P B).real A = (∑ g ∈ G with ∑ i, g i = a, (∏ i, (Nat.choose (m i) (g i) : ℝ)) *
        (jointReadLaw n m g k ε).real {r | (g, r) ∈ A}) / M.choose a := by
    rw [measureReal_def, cond_apply (Set.to_countable B).measurableSet, ENNReal.toReal_mul,
      ENNReal.toReal_inv, inv_mul_eq_div, ← measureReal_def, ← measureReal_def, hmass,
      fiber_mass m k ε hm a ψ A, mul_div_mul_right _ _ hq]
  constructor
  · intro g
    rw [conditional]
    have hterm (g' : Fin n → ℕ) :
        (jointReadLaw n m g' k ε).real {r | (g', r) ∈ {x | x.1 = g}} =
          if g' = g then 1 else 0 := by
      by_cases heq : g' = g <;> simp [heq]
    simp only [hterm, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_filter]
    by_cases h : ∑ i, g i = a
    · by_cases hg : g ∈ G
      · simp [h, hg]
      · obtain ⟨i, hi⟩ := outside_box hg
        have hzero : (∏ i, (Nat.choose (m i) (g i) : ℝ)) = 0 :=
          prod_eq_zero (mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])
        simp [hzero]
    · simp [h]
  · rw [conditional, show z n a = _ from last_row m L a]
    refine congrArg (· / (M.choose a : ℝ)) (sum_congr rfl fun g hg => ?_)
    have hle : ∀ i, g i ≤ m i := fun i =>
      Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hg).1 i))
    rw [prod_mul_distrib]
    exact congrArg (_ * ·) (genotype_likelihood n m g k l ε hm hle).2

end CountLikelihood
