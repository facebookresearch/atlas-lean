/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
public import Domains.Biology.StatisticalGenetics.GenotypeLikelihood

/-!
# Site allele frequency likelihood and its EM iteration

Sample reference dosages independently from binomial laws at an allele frequency, then reads
from the dosages. When every ploidy is positive, the likelihood of the observed reads at a site is
the product over samples of the sums, over dosages, of the read likelihood times the binomial mass.
When moreover total ploidy and the probability of the observed reads are positive, the EM step for
the allele frequency is the expected total reference dosage given the reads, divided by total
ploidy. The declarations keep the names under which they were first stated as a wanted
definition.
-/

@[expose] public section

namespace WantedExt.Biology.SiteAlleleFrequencyWanted

open MeasureTheory ProbabilityTheory GenotypeLikelihoodWanted
open scoped unitInterval

/-- Independent binomial reference dosages followed by the conditional joint read law.
The first coordinate records dosages and the second records reads. -/
noncomputable def genotypeReadLaw (n : ℕ) (m k : Fin n → ℕ)
    (ε : (i : Fin n) → Fin (k i) → unitInterval) (ψ : unitInterval) :
    Measure ((Fin n → ℕ) × ((i : Fin n) → Fin (k i) → Bool)) :=
  (Measure.pi fun i : Fin n => binomial (m i) ψ).bind fun g =>
    (jointReadLaw n m g k ε).map (fun r => (g, r))

/-- The real mass, under the joint dosage-and-read measure, of the event that every sample has its
observed ordered read vector. -/
noncomputable def siteLikelihood (n : ℕ) (m k l : Fin n → ℕ)
    (ε : (i : Fin n) → Fin (k i) → unitInterval) (ψ : unitInterval) : ℝ :=
  (genotypeReadLaw n m k ε ψ).real
    {x | x.2 = fun i => orderedReads (k i) (l i)}

/-- Expected total reference dosage conditional on the observed reads, divided by total
ploidy. This is the allele-frequency EM step when the conditioning event has positive
probability and total ploidy is positive. -/
noncomputable def emStep (n : ℕ) (m k l : Fin n → ℕ)
    (ε : (i : Fin n) → Fin (k i) → unitInterval) (ψ : unitInterval) : ℝ :=
  1 / (∑ i, (m i : ℝ)) *
    ∫ x, (∑ i, (x.1 i : ℝ)) ∂(cond (genotypeReadLaw n m k ε ψ)
      {x | x.2 = fun i => orderedReads (k i) (l i)})

-- The read law of a sample with positive ploidy is a probability measure.
private lemma isProbabilityMeasure_readLaw (m g k : ℕ) (ε : Fin k → unitInterval) (hm : 1 ≤ m) :
    IsProbabilityMeasure (readLaw m g k ε) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))) := by
    constructor
    have hm0 : (m : ENNReal) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    simp [Measure.uniformOfFinset, ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top m)]
  unfold readLaw
  infer_instance

-- On the event that every sample has its observed reads, the joint dosage-and-read law is the
-- finite sum, over dosage vectors below the ploidies, of point masses weighted by the products of
-- the read likelihoods and the binomial masses.
private lemma restrict_genotypeReadLaw (n : ℕ) (m k l : Fin n → ℕ)
    (ε : (i : Fin n) → Fin (k i) → unitInterval) (ψ : unitInterval) (hm : ∀ i, 1 ≤ m i) :
    (genotypeReadLaw n m k ε ψ).restrict {x | x.2 = fun i => orderedReads (k i) (l i)} =
      ∑ g ∈ Fintype.piFinset (fun i => Finset.range (m i + 1)),
        (∏ i, readLaw (m i) (g i) (k i) (ε i) {orderedReads (k i) (l i)} *
          binomial (m i) ψ {g i}) • Measure.dirac (g, fun i => orderedReads (k i) (l i)) := by
  have : ∀ (g : Fin n → ℕ) (i : Fin n), IsProbabilityMeasure (readLaw (m i) (g i) (k i) (ε i)) :=
    fun g i => isProbabilityMeasure_readLaw _ _ _ _ (hm i)
  refine Measure.ext_of_singleton fun x => ?_
  obtain ⟨g, r⟩ := x
  rw [Measure.restrict_apply (measurableSet_singleton _)]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  by_cases hr : r = fun i => orderedReads (k i) (l i)
  · subst hr
    have hinter : ({(g, fun i => orderedReads (k i) (l i))} : Set _) ∩
        {x : (Fin n → ℕ) × ((i : Fin n) → Fin (k i) → Bool) |
          x.2 = fun i => orderedReads (k i) (l i)} = {(g, fun i => orderedReads (k i) (l i))} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · exact fun h => h.1
      · rintro rfl
        exact ⟨rfl, rfl⟩
    rw [hinter, genotypeReadLaw,
      Measure.bind_apply (measurableSet_singleton _) (Measurable.of_discrete).aemeasurable]
    have hκ : ∀ g' : Fin n → ℕ, ((jointReadLaw n m g' k ε).map fun r => (g', r))
        {(g, fun i => orderedReads (k i) (l i))} =
        ({g} : Set (Fin n → ℕ)).indicator
          (fun _ => jointReadLaw n m g k ε {fun i => orderedReads (k i) (l i)}) g' := by
      intro g'
      rw [Measure.map_apply measurable_prodMk_left (measurableSet_singleton _)]
      by_cases hg : g' = g
      · subst hg
        rw [Set.indicator_of_mem (Set.mem_singleton _)]
        congr 1
        ext r
        simp
      · rw [Set.indicator_of_notMem (by simpa using hg)]
        convert measure_empty (μ := jointReadLaw n m g' k ε)
        ext r
        simp [hg]
    simp_rw [hκ]
    rw [lintegral_indicator_const (measurableSet_singleton g), Measure.pi_singleton]
    unfold jointReadLaw
    rw [Measure.pi_singleton, ← Finset.prod_mul_distrib]
    by_cases hgm : g ∈ Fintype.piFinset (fun i => Finset.range (m i + 1))
    · rw [Finset.sum_eq_single_of_mem g hgm]
      · simp
      · intro g' _ hg'
        simp [Ne.symm hg']
    · rw [Finset.sum_eq_zero]
      · obtain ⟨i, hi⟩ : ∃ i, m i < g i := by
          simp only [Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hgm
          obtain ⟨i, hi⟩ := hgm
          exact ⟨i, by omega⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [binomial_singleton, Nat.choose_eq_zero_of_lt hi]
        simp
      · intro g' hg'
        have : g' ≠ g := fun h => hgm (h ▸ hg')
        simp [this]
  · have hinter : ({(g, r)} : Set _) ∩
        {x : (Fin n → ℕ) × ((i : Fin n) → Fin (k i) → Bool) |
          x.2 = fun i => orderedReads (k i) (l i)} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact hr
    rw [hinter, measure_empty]
    symm
    refine Finset.sum_eq_zero fun g' _ => ?_
    have : (g, r) ≠ (g', fun i => orderedReads (k i) (l i)) := fun h => hr (congrArg Prod.snd h)
    simp [this]

-- A sum over dosage vectors of a product of per-sample weights times the total dosage splits into
-- per-sample dosage-weighted sums times the other samples' sums.
private lemma sum_prod_mul_sum (n : ℕ) (t : Fin n → Finset ℕ) (a : Fin n → ℕ → ℝ) :
    ∑ g ∈ Fintype.piFinset t, (∏ i, a i (g i)) * ∑ j, (g j : ℝ) =
      ∑ j, (∑ h ∈ t j, (h : ℝ) * a j h) * ∏ i ∈ Finset.univ.erase j, ∑ h ∈ t i, a i h := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hprod : ∀ g : Fin n → ℕ, (∏ i, a i (g i)) * (g j : ℝ) =
      ∏ i, (if i = j then (g i : ℝ) else 1) * a i (g i) := by
    intro g
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j]
    simp [mul_comm]
  simp_rw [hprod]
  rw [← Finset.prod_univ_sum t (fun i h => (if i = j then (h : ℝ) else 1) * a i h),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [Finset.ne_of_mem_erase hi]

-- The site likelihood is the product, over samples, of the sums over dosages of the read
-- likelihood times the binomial mass.
theorem siteLikelihood_eq_prod_sum (n : ℕ) (m k l : Fin n → ℕ)
    (ε : (i : Fin n) → Fin (k i) → unitInterval) (hm : ∀ i, 1 ≤ m i) (ψ : unitInterval) :
    siteLikelihood n m k l ε ψ =
      ∏ i, ∑ g ∈ Finset.range (m i + 1),
        (readLaw (m i) g (k i) (ε i)).real {orderedReads (k i) (l i)} *
          ((m i).choose g * (ψ : ℝ) ^ g * (1 - (ψ : ℝ)) ^ (m i - g)) := by
  have hfin : ∀ g : Fin n → ℕ,
      (∏ i, readLaw (m i) (g i) (k i) (ε i) {orderedReads (k i) (l i)} *
        binomial (m i) ψ {g i}) ≠ ⊤ := fun g =>
    ENNReal.prod_ne_top fun i _ =>
      have := isProbabilityMeasure_readLaw (m i) (g i) (k i) (ε i) (hm i)
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  rw [siteLikelihood, ← measureReal_restrict_apply_univ, restrict_genotypeReadLaw n m k l ε ψ hm,
    measureReal_def, FunLike.coe_sum, Finset.sum_apply, ENNReal.toReal_sum]
  · simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, binomial_real_singleton]
  · exact fun g _ => by simpa using hfin g

-- Where total ploidy and every sample's likelihood are positive, the EM step is the average, over
-- samples, of the posterior mean dosages, divided by the mean ploidy.
theorem emStep_eq_sum_div (n : ℕ) (m k l : Fin n → ℕ)
    (ε : (i : Fin n) → Fin (k i) → unitInterval) (hm : ∀ i, 1 ≤ m i) (ψ : unitInterval)
    (hden : ∀ i, 0 < ∑ g ∈ Finset.range (m i + 1),
      (readLaw (m i) g (k i) (ε i)).real {orderedReads (k i) (l i)} *
        ((m i).choose g * (ψ : ℝ) ^ g * (1 - (ψ : ℝ)) ^ (m i - g))) :
    emStep n m k l ε ψ = 1 / (∑ i, (m i : ℝ)) *
      ∑ i, (∑ g ∈ Finset.range (m i + 1), (g : ℝ) *
          (readLaw (m i) g (k i) (ε i)).real {orderedReads (k i) (l i)} *
            ((m i).choose g * (ψ : ℝ) ^ g * (1 - (ψ : ℝ)) ^ (m i - g))) /
        (∑ g ∈ Finset.range (m i + 1),
          (readLaw (m i) g (k i) (ε i)).real {orderedReads (k i) (l i)} *
            ((m i).choose g * (ψ : ℝ) ^ g * (1 - (ψ : ℝ)) ^ (m i - g))) := by
  set a : Fin n → ℕ → ℝ := fun i g =>
    (readLaw (m i) g (k i) (ε i)).real {orderedReads (k i) (l i)} *
      ((m i).choose g * (ψ : ℝ) ^ g * (1 - (ψ : ℝ)) ^ (m i - g)) with ha
  have hw : ∀ g : Fin n → ℕ,
      (∏ i, readLaw (m i) (g i) (k i) (ε i) {orderedReads (k i) (l i)} *
        binomial (m i) ψ {g i}).toReal = ∏ i, a i (g i) := by
    intro g
    rw [ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, binomial_real_singleton]
  have hfin : ∀ g : Fin n → ℕ,
      (∏ i, readLaw (m i) (g i) (k i) (ε i) {orderedReads (k i) (l i)} *
        binomial (m i) ψ {g i}) ≠ ⊤ := fun g =>
    ENNReal.prod_ne_top fun i _ =>
      have := isProbabilityMeasure_readLaw (m i) (g i) (k i) (ε i) (hm i)
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hint : ∫ x in {x : (Fin n → ℕ) × ((i : Fin n) → Fin (k i) → Bool) |
        x.2 = fun i => orderedReads (k i) (l i)}, (∑ i, (x.1 i : ℝ)) ∂genotypeReadLaw n m k ε ψ =
      ∑ g ∈ Fintype.piFinset (fun i => Finset.range (m i + 1)),
        (∏ i, a i (g i)) * ∑ i, (g i : ℝ) := by
    rw [restrict_genotypeReadLaw n m k l ε ψ hm, integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [integral_smul_measure, integral_dirac, hw, smul_eq_mul]
    · exact fun g _ => (integrable_dirac (by simp)).smul_measure (hfin g)
  have hden' : ∀ j, ∏ i ∈ Finset.univ.erase j, ∑ g ∈ Finset.range (m i + 1), a i g ≠ 0 :=
    fun j => (Finset.prod_pos fun i _ => hden i).ne'
  rw [emStep, ProbabilityTheory.cond, integral_smul_measure, hint, ENNReal.toReal_inv,
    ← measureReal_def, ← siteLikelihood, siteLikelihood_eq_prod_sum n m k l ε hm ψ,
    sum_prod_mul_sum n (fun i => Finset.range (m i + 1)) a, smul_eq_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_inv, mul_comm (∑ h ∈ _, _),
    ← mul_assoc, mul_assoc _ _ (∏ i ∈ _, _), inv_mul_cancel₀ (hden' j), mul_one, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [ha, mul_assoc]

-- The hypothesis `hl` and the binder names `hM` and `hden` are kept from the wanted signature; the
-- definition does not use `hl` or `hM`.
set_option linter.unusedVariables false in
/-- Site allele frequency likelihood and its EM iteration, bundled as a pair of functions
with their defining conditions. The first function is the probability of the observed reads
under independent Hardy–Weinberg binomial dosages, and is specified by the product of the
sample likelihood sums. The second is the conditional expected total reference dosage
normalized by total ploidy, specified by the sum of posterior weighted likelihood ratios.
Its value at the current frequency is the next EM iterate.

Here `L i g` is the conditional probability of sample `i`'s ordered biallelic reads from
`readLaw`, and `f m g ψ` is the binomial mass from
`ProbabilityTheory.binomial_real_singleton`. Sample ploidies are positive integers and
`l i ≤ k i`. Error probabilities and allele frequencies include both endpoints of `[0, 1]`,
and read coverage may be zero. The likelihood is specified for every frequency; the EM
function is specified only when total ploidy and all sample likelihood denominators are
positive. Its values outside that domain are unrestricted.

Source: ATLAS, "Site allele frequency likelihood and its EM iteration",
https://github.com/facebookresearch/atlas-lean; H. Li, "A statistical framework for SNP
calling, mutation discovery, association mapping and population genetical parameter
estimation from sequencing data", Bioinformatics 27 (2011), 2987–2993, Section 2.3.1,
Equations (3)–(5), https://doi.org/10.1093/bioinformatics/btr509. -/
@[nolint defsWithUnderscore unusedArguments]
public noncomputable def site_allele_frequency_likelihood_em (n : ℕ) (m k l : Fin n → ℕ)
    (ε : (i : Fin n) → Fin (k i) → unitInterval)
    (hm : ∀ i, 1 ≤ m i) (hl : ∀ i, l i ≤ k i) :
    let M : ℝ := ∑ i, (m i : ℝ)
    let L : Fin n → ℕ → ℝ := fun i g =>
      (readLaw (m i) g (k i) (ε i)).real {orderedReads (k i) (l i)}
    let f : ℕ → ℕ → unitInterval → ℝ := fun m g ψ =>
      (m.choose g : ℝ) * (ψ : ℝ) ^ g * (1 - (ψ : ℝ)) ^ (m - g)
    { model : (unitInterval → ℝ) × (unitInterval → ℝ) //
      (∀ ψ : unitInterval, model.1 ψ = siteLikelihood n m k l ε ψ ∧
        model.1 ψ = ∏ i, ∑ g ∈ Finset.range (m i + 1), L i g * f (m i) g ψ) ∧
      (∀ (ψ : unitInterval) (hM : 0 < M)
        (hden : ∀ i, 0 < ∑ g ∈ Finset.range (m i + 1), L i g * f (m i) g ψ),
        model.2 ψ = emStep n m k l ε ψ ∧
        model.2 ψ = 1 / M *
          ∑ i, (∑ g ∈ Finset.range (m i + 1), (g : ℝ) * L i g * f (m i) g ψ) /
            (∑ g ∈ Finset.range (m i + 1), L i g * f (m i) g ψ)) } :=
  ⟨(siteLikelihood n m k l ε, emStep n m k l ε),
    fun ψ => ⟨rfl, siteLikelihood_eq_prod_sum n m k l ε hm ψ⟩,
    fun ψ _ hden => ⟨rfl, emStep_eq_sum_div n m k l ε hm ψ hden⟩⟩

end WantedExt.Biology.SiteAlleleFrequencyWanted
