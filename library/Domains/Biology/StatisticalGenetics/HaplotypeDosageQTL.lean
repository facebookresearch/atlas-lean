/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.HaplotypeDosageQTLDefs
import Mathlib.Data.List.FinRange
import MathlibExt.MeasureTheory.Measure.PiWithDensity
import MathlibExt.Probability.Quantile

/-!
# Identities for the haplotype-dosage QTL model

We count the fibres of the two uniform position draws before averaging over the genotype.
This gives both the total dosages and the interpretation of the relationship matrices
as scaled matching probabilities. The cutoff is attained because the scan statistic
has only finitely many possible values under stratified permutations.

The source comparisons in the statement are inherited. The identities below are derived
here from the specified model. Fit regularity ensures that the posterior integrals have
their statistical meaning; the finite cutoff argument works even for arbitrary real scores.

## References

* [R. R. Amadeu, P. R. Muñoz, C. Zheng and J. B. Endelman, *QTL mapping in outbred
  tetraploid (and diploid) diallel populations*, Genetics 219 (2021), iyab124
  (Materials and methods, "QTL model", Eqs. (1)–(9), "Bayesian implementation",
  "Polygenic effects" and "Model selection")][amadeu2021qtl] (not read; unverified).
-/

public section

namespace WantedExt.Biology.HaplotypeDosageQTLWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

section Positions

variable (d : Diallel)

private theorem homologs_map (g : Geno d) :
    Finset.univ.val.map (homologAt d g) = g.toMultiset := by
  have enumerate (l : List (Hap d)) (n : ℕ) (h : l.length = n) :
      (Finset.univ : Finset (Fin n)).val.map (fun r => l.get (Fin.cast h.symm r)) =
        (l : Multiset (Hap d)) := by
    subst n
    rw [Finset.val_univ_fin, Multiset.map_coe, ← List.ofFn_eq_map]
    exact congrArg (fun xs : List (Hap d) => (xs : Multiset (Hap d))) (List.ofFn_get l)
  exact (enumerate g.toMultiset.toList d.ploidy (by simp)).trans (Multiset.coe_toList _)

-- Enumerate two-element subsets *before* mapping positions to possibly repeated labels.
private theorem pairs_map :
    (Finset.univ : Finset (HomologPair d)).val.map (fun rs =>
      ({rs.val.1, rs.val.2} : Multiset (Fin d.ploidy))) =
        (Finset.univ : Finset (Fin d.ploidy)).val.powersetCard 2 := by
  let e : HomologPair d ↪ Finset (Fin d.ploidy) :=
    ⟨fun rs => {rs.val.1, rs.val.2}, by
      rintro ⟨⟨r, s⟩, hrs⟩ ⟨⟨t, u⟩, htu⟩ h
      change ({r, s} : Finset _) = {t, u} at h
      have he (i) := Finset.ext_iff.mp h i
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      change r < s at hrs
      change t < u at htu
      have := he r
      have := he s
      grind⟩
  have henum : Finset.univ.map e = Finset.univ.powersetCard 2 := by
    ext t
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · rintro ⟨rs, rfl⟩
      exact Finset.card_pair rs.property.ne
    · intro ht
      obtain ⟨r, s, hne, rfl⟩ := Finset.card_eq_two.mp ht
      rcases hne.lt_or_gt with h | h
      · exact ⟨⟨(r, s), h⟩, rfl⟩
      · exact ⟨⟨(s, r), h⟩, Finset.pair_comm s r⟩
  rw [← Finset.map_val_val_powersetCard, ← henum, Finset.map_val, Multiset.map_map]
  congr 1
  funext rs
  exact (Finset.insert_val_of_notMem (show rs.val.1 ∉ ({rs.val.2} : Finset _) by
    simpa using rs.property.ne)).symm

private theorem pair_count : Fintype.card (HomologPair d) = d.ploidy.choose 2 := by
  simpa using congrArg Multiset.card (pairs_map d)

private theorem dip_count (g : Geno d) (k : Dip d) :
    ((Finset.univ : Finset (HomologPair d)).val.map fun rs =>
      s(homologAt d g rs.val.1, homologAt d g rs.val.2)).count k =
        diplotypeMultiplicity d g k := by
  have hinj : Function.Injective (Sym2.toMultiset (α := Hap d)) := by
    intro a b h
    ext x
    rw [← Sym2.mem_toMultiset, ← Sym2.mem_toMultiset, h]
  rw [← Multiset.count_map_eq_count' _ _ hinj, Multiset.map_map]
  unfold diplotypeMultiplicity
  conv_rhs => rw [← homologs_map d g, Multiset.powersetCard_map, ← pairs_map d,
    Multiset.map_map]
  rfl

end Positions

private theorem label_law {R K : Type} [Fintype R] [Nonempty R] [DecidableEq K]
    (d : Diallel) (P : InheritancePosterior d) (i : Fin d.clones) (j : Fin d.loci)
    (f : Geno d → R → K) (k : K) :
    (((genotypeLaw d P i j).bind fun g => (uniformFiniteLaw R).map (f g)) k).toReal =
      (∑ g ∈ d.states (d.population i) j,
        ((Finset.univ.val.map (f g)).count k : ℝ) * P.probability i j g) / Fintype.card R := by
  have hmap (g : Geno d) : (((uniformFiniteLaw R).map (f g)) k).toReal =
      ((Finset.univ.val.map (f g)).count k : ℝ) / Fintype.card R := by
    have hf : ((uniformFiniteLaw R).map (f g)) k =
        ∑ r with k = f g r, uniformFiniteLaw R r := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : k = f g r <;> simp [h]
    rw [hf, Multiset.count_map]
    simp [uniformFiniteLaw, nsmul_eq_mul, div_eq_mul_inv, Finset.card]
  rw [PMF.bind_apply, tsum_eq_sum (s := d.states (d.population i) j),
    ENNReal.toReal_sum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [ENNReal.toReal_mul, hmap, genotypeLaw, PMF.ofFinset_apply,
      ENNReal.toReal_ofReal (P.nonneg i j g)]
    ring
  · exact fun g _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  · intro g hg
    simp [genotypeLaw, P.supported i j g hg]

private theorem hap_law (d : Diallel) (P : InheritancePosterior d)
    (i : Fin d.clones) (j : Fin d.loci) (k : Hap d) :
    (homologLabelLaw d P i j k).toReal = haplotypeDosage d P i j k / d.ploidy := by
  have : NeZero d.ploidy := ⟨by have := d.ploidy_two; omega⟩
  simpa only [homologLabelLaw, homologs_map, Fintype.card_fin, haplotypeDosage,
    haplotypeMultiplicity] using label_law d P i j (homologAt d) k

private theorem dip_law (d : Diallel) (P : InheritancePosterior d)
    (i : Fin d.clones) (j : Fin d.loci) (k : Dip d) :
    (diplotypeLabelLaw d P i j k).toReal = diplotypeDosage d P i j k / d.ploidy.choose 2 := by
  have : Nonempty (HomologPair d) := Fintype.card_pos_iff.mp
    ((pair_count d).symm ▸ Nat.choose_pos d.ploidy_two)
  simpa only [diplotypeLabelLaw, dip_count, pair_count, diplotypeDosage] using label_law d P i j
    (fun g (rs : HomologPair d) => s(homologAt d g rs.val.1, homologAt d g rs.val.2)) k

private theorem dosage_sum {K : Type} [Fintype K] (p : PMF K) (W : K → ℝ) (n : ℕ)
    (h : ∀ k, (p k).toReal = W k / n) : (∑ k, W k) = n := by
  have hsum := congrArg ENNReal.toReal p.tsum_coe
  rw [tsum_fintype, ENNReal.toReal_sum (fun k _ => p.apply_ne_top k), ENNReal.toReal_one] at hsum
  simp_rw [h, ← Finset.sum_div] at hsum
  exact (div_eq_one_iff_eq (by intro hn; simp [hn] at hsum)).mp hsum

section Relationships

variable {n l : ℕ} {K : Type} [Fintype K]

private theorem equality_probability (p q : PMF K) :
    labelEqualityProbability p q = ∑ k, (p k).toReal * (q k).toReal := by
  have h (k : K) : ((q.map fun k' => (k, k')).toOuterMeasure {x | x.1 = x.2}) = q k := by
    rw [PMF.toOuterMeasure_map_apply]
    have : (fun k' => (k, k')) ⁻¹' {x : K × K | x.1 = x.2} = {k} := by ext; simp [eq_comm]
    rw [this, PMF.toOuterMeasure_apply_singleton]
  rw [labelEqualityProbability, independentLabelDraws, PMF.toOuterMeasure_bind_apply,
    tsum_fintype]
  simp only [h, ENNReal.toReal_sum (fun k _ => ENNReal.mul_ne_top (p.apply_ne_top k)
    (q.apply_ne_top k)), ENNReal.toReal_mul]

private theorem relationship_psd (W : Fin n → Fin l → K → ℝ) (c : ℕ) (S : Finset (Fin l)) :
    (relationship W c S).PosSemidef := by
  let A : Fin l → Matrix (Fin n) K ℝ := fun j => Matrix.of fun i k => W i j k
  have h : relationship W c S = ((c : ℝ) * S.card)⁻¹ •
      ∑ j ∈ S, A j * (A j).conjTranspose := by
    ext i i'
    simp [relationship, Matrix.sum_apply, Matrix.mul_apply, A, div_eq_inv_mul]
  rw [h]
  exact (Matrix.posSemidef_sum S fun j _ =>
    Matrix.posSemidef_self_mul_conjTranspose (A j)).smul (by positivity)

private theorem relationship_matching (W : Fin n → Fin l → K → ℝ)
    (law : Fin n → Fin l → PMF K) (c : ℕ) (hc : 0 < c)
    (h : ∀ i j k, (law i j k).toReal = W i j k / c) (S : Finset (Fin l)) (i i' : Fin n) :
    relationship W c S i i' = (c : ℝ) * matchingProbability law S i i' := by
  simp only [relationship, matchingProbability, equality_probability, h, div_mul_div_comm,
    ← Finset.sum_div]
  have hc' : (c : ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc, ← mul_div_assoc, mul_div_mul_left _ _ hc', div_div]

end Relationships

private theorem polygenic_psd (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (j : Fin d.loci) : (polygenicCovariance d P b j).PosSemidef := by
  -- Lift each relationship along the projection to clones and mask the other block.
  let S := outsideChromosome d j
  let proj : Bool × Fin d.clones → Fin d.clones := Prod.snd
  let mask (t : Bool) := Matrix.diagonal (fun x : Bool × Fin d.clones =>
    if x.1 = t then (1 : ℝ) else 0)
  have ha := ((relationship_psd (haplotypeDosage d P) d.ploidy S).submatrix proj).smul
    b.additiveVariance.coe_nonneg
  have hd := ((relationship_psd (diplotypeDosage d P) (d.ploidy.choose 2) S).submatrix proj).smul
    b.dominanceVariance.coe_nonneg
  convert (ha.mul_mul_conjTranspose_same (mask false)).add
    (hd.mul_mul_conjTranspose_same (mask true)) using 1
  ext ⟨u, i⟩ ⟨v, i'⟩
  cases u <;> cases v <;>
    simp [mask, Matrix.diagonal_mul, Matrix.mul_diagonal,
      polygenicCovariance, additiveRelationship, dominanceRelationship, proj, S]

private theorem response_density (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (Q : Finset (Fin d.loci)) (qtl : Bool) (θ : Parameters d) :
    responseLaw d P b Q qtl θ =
      volume.withDensity (fun y => ENNReal.ofReal (likelihood d P b Q qtl y θ)) := by
  let μ := predictor d P Q qtl θ
  let v := b.residualVariance
  have hv : b.residualVariance ≠ 0 := b.residual_pos.ne'
  have (i : Observation d) : SigmaFinite (volume.withDensity (gaussianPDF (μ i) v)) :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ => gaussianPDF_ne_top)
  rw [responseLaw, residualLaw, Measure.pi_map_pi (f := fun i (x : ℝ) => μ i + x)
    (fun _ => by fun_prop)]
  simp_rw [gaussianReal_map_const_add, zero_add, gaussianReal_of_var_ne_zero _ hv]
  rw [Measure.pi_withDensity (fun i => measurable_gaussianPDF (μ i) v), ← volume_pi]
  congr 1
  funext y
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg (μ i) v (y i)).symm

private theorem threshold_bound (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (y : Observation d → ℝ) (level : ℝ)
    (hlevel : 0 < level ∧ level < 1) :
    1 - level ≤ permutationCDF d P b y (permutationThreshold d P b y level) := by
  classical
  have : Nonempty (StratifiedPermutation d) := ⟨⟨Equiv.refl _, fun _ => rfl⟩⟩
  let score (π : StratifiedPermutation d) := scanMaximum d (permutedPosterior d P π) b y
  let p := (uniformFiniteLaw (StratifiedPermutation d)).map score
  have h (a : ℝ) : cdf p.toMeasure a = permutationCDF d P b y a := by
    rw [cdf_eq_real, Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ measurableSet_Iic,
      PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype, permutationCDF,
      Finset.sum_div]
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun π _ => ?_
      simp [Set.indicator_apply, score, uniformFiniteLaw, div_eq_mul_inv, apply_ite ENNReal.toReal]
    · intro π _
      rw [Set.indicator_apply]
      split
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top
  have hu : 1 - level ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hlevel.2, sub_lt_self _ hlevel.1⟩
  simpa only [cdfQuantile, ite_eq_left hu, h, permutationThreshold] using
    cdfQuantile_mem p.toMeasure hu

/-- Haplotype-dosage QTL regression and posterior IBD relationships for a connected diallel.
Finite inheritance-restricted multiset states have normalized inheritance-HMM posteriors.
A random homolog label is obtained by drawing a genotype and then a uniform homolog position;
a random diplotype label instead uses a uniform unordered pair of distinct positions.
Distinct positions retain their multiplicity even when their labels agree. Two clones' labels
are drawn independently, including when the clone indices coincide.
The Gaussian residual law, common nuisance prior, Gaussian GCA null, and chromosome-excluded
Gaussian polygenic law define both fits and their posterior DIC scores. BayesC marginals are
specified by a supplied joint prior with exact zero sums; independence of constrained effects
is not assumed. Positive variances, nontrivial inclusion probabilities, even ploidy at least two,
nonempty scan/averaging sets, a level strictly between 0 and 1, and, for every stratified
permutation, scanned locus and fit, a positive finite marginal likelihood and an integrable
posterior mean and deviance are explicit conditions. Measurements and their covariates use arbitrary
finite clone-specific counts. Stratified permutations shuffle genotype posteriors within populations
while fixing responses and the observation design, and recompute posterior-dependent polygenic
relationships for each fit. The epistasis dosage uses the displayed product of single-locus
posteriors. The wanted claims: (1) at each clone and locus the haplotype dosages sum to the ploidy
`φ` and the diplotype dosages to `φ choose 2`; (2) the random homolog label is haplotype `k` with
probability (dosage of `k`)`/φ`, and the random diplotype label is `kk'` with probability (dosage of
`kk'`)`/(φ choose 2)`; (3) the two-locus epistasis dosage is the product of the two single-locus
haplotype dosages; (4) for any additive effects, the expected additive value of a cross is `φ/2`
times the sum of the general combining abilities (mean haplotype effects) of its dam and sire; (5)
for every nonempty locus set `S`, the additive and dominance relationship matrices over `S` are
positive semidefinite and equal `φ`, respectively `φ choose 2`, times the mean over `S` of the
probability that independent homolog (respectively diplotype) labels of the two clones agree; (6) at
each scanned locus the polygenic covariance matrix is positive semidefinite and is the covariance of
the polygenic Gaussian law; (7) each fit's response law has the Gaussian likelihood as its density;
(8) the permutation distribution function of the scan maximum is at least `1 - level` at the
permutation threshold; (9) a locus is detected exactly when it is scanned and `DIC(null) - DIC(QTL)`
exceeds the threshold.

Source: R. R. Amadeu, P. R. Muñoz, C. Zheng and J. B. Endelman, "QTL mapping in outbred
tetraploid (and diploid) diallel populations", Genetics 219 (2021), iyab124, Equations 1–9
and "Model selection", https://doi.org/10.1093/genetics/iyab124. The source states the dosages, the
model and the relationship matrices, with `A` and `D` read as `φ` and `φ choose 2` times IBD
probabilities (Equations 2–9). The source does not prove claims (1), (4), (6), (7) or (8), or the
positive semidefiniteness in (5). In the source the BayesC mixing probabilities and the variances
carry priors, the genome scan's alternative is the additive model (Equation 1), polygenic
relationships average the chromosomes that contain no QTL, and permutations shuffle phenotypes
within each F1 population; here the hyperparameters are fixed, the QTL fit also has digenic
dominance and a dominance polygenic effect, only the scanned locus's chromosome is left out, and
genotype posteriors are shuffled. -/
public theorem model_identities (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (y : Observation d → ℝ) (level : ℝ)
    (hlevel : 0 < level ∧ level < 1) (hfit : FitRegularity d P b y) :
    (∀ i j, (∑ k, haplotypeDosage d P i j k) = d.ploidy ∧
      (∑ k, diplotypeDosage d P i j k) = Nat.choose d.ploidy 2) ∧
    (∀ i j, (∀ k, (homologLabelLaw d P i j k).toReal =
      haplotypeDosage d P i j k / d.ploidy) ∧
      (∀ k, (diplotypeLabelLaw d P i j k).toReal =
        diplotypeDosage d P i j k / Nat.choose d.ploidy 2)) ∧
    (∀ i j j' k k', epistasisDosage d P i j j' k k' =
      haplotypeDosage d P i j k * haplotypeDosage d P i j' k') ∧
    (∀ α j q, expectedCrossAdditive d α j q = (d.ploidy : ℝ) / 2 *
      (generalCombiningAbility d α j (d.dam q) + generalCombiningAbility d α j (d.sire q))) ∧
    (∀ (S : Finset (Fin d.loci)), S.Nonempty →
      (additiveRelationship d P S).PosSemidef ∧ (dominanceRelationship d P S).PosSemidef ∧
      ∀ i i', additiveRelationship d P S i i' = (d.ploidy : ℝ) *
        matchingProbability (homologLabelLaw d P) S i i' ∧
        dominanceRelationship d P S i i' = (Nat.choose d.ploidy 2 : ℝ) *
          matchingProbability (diplotypeLabelLaw d P) S i i') ∧
    (∀ j ∈ d.scan, (polygenicCovariance d P b j).PosSemidef ∧
      ∀ x z, covariance (fun u => u.ofLp x) (fun u => u.ofLp z) (polygenicLaw d P b j) =
        polygenicCovariance d P b j x z) ∧
    (∀ Q qtl θ, responseLaw d P b Q qtl θ =
      volume.withDensity (fun y => ENNReal.ofReal (likelihood d P b Q qtl y θ))) ∧
    (1 - level ≤ permutationCDF d P b y (permutationThreshold d P b y level)) ∧
    (∀ j, detected d P b y level j ↔ j ∈ d.scan ∧
      permutationThreshold d P b y level < dic d P b j false y - dic d P b j true y) := by
  -- The named hypothesis belongs to the model's interface. Discard all three clauses:
  -- they justify interpreting DIC, but the cutoff argument takes arbitrary real scores.
  obtain ⟨-, -, -⟩ := hfit
  have hp : 0 < d.ploidy := lt_of_lt_of_le (by decide : 0 < 2) d.ploidy_two
  refine ⟨fun i j => ⟨dosage_sum _ _ _ (hap_law d P i j), dosage_sum _ _ _ (dip_law d P i j)⟩,
    fun i j => ⟨hap_law d P i j, dip_law d P i j⟩, ?_, ?_, ?_, ?_, response_density d P b,
    threshold_bound d P b y level hlevel, fun _ => Iff.rfl⟩
  · intro i j j' k k'
    rw [epistasisDosage, haplotypeDosage, haplotypeDosage, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    ring
  · intro α j q
    unfold expectedCrossAdditive generalCombiningAbility
    field_simp
  · intro S _
    exact ⟨relationship_psd _ _ _, relationship_psd _ _ _, fun i i' =>
      ⟨relationship_matching _ _ _ hp (hap_law d P) S i i',
       relationship_matching _ _ _ (Nat.choose_pos d.ploidy_two) (dip_law d P) S i i'⟩⟩
  · intro j _
    have h := polygenic_psd d P b j
    exact ⟨h, covariance_eval_multivariateGaussian h⟩

end WantedExt.Biology.HaplotypeDosageQTLWanted
