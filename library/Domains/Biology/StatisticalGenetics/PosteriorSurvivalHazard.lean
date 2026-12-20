/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.Kinship
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm


/-!
# Posterior survival and hazard of a possible carrier

The genotype and family-history model, posterior survival, and survival-weighted hazards.

Source: G. Nuel, A. Lefebvre and O. Bouaziz, "Computing individual risks based on family
history in genetic disease in the presence of competing risks", Computational and
Mathematical Methods in Medicine 2017 (2017), 9193630, Section 2.1, Equation (1),
Section 2.2, Theorem 1, Section 2.3, Theorem 2, Equations (9)–(10), and Appendix B,
Equations (B.2) and (B.5), https://doi.org/10.1155/2017/9193630.
-/

@[expose] public section

namespace WantedExt.Biology.PosteriorSurvivalHazardWanted

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Biology.StatisticalGenetics.Kinship
open scoped ENNReal NNReal

/-- Ordered paternal and maternal disease-allele indicators; `00` is non-carrier. -/
abbrev Genotype := Fin 2 → Bool

/-- Mendelian transmission chooses each parental allele independently with probability `1/2`. -/
noncomputable def transmission (father mother child : Genotype) : ℝ≥0∞ :=
  ∑ a : Fin 2, ∑ b : Fin 2,
    if child = (fun k => if k = 0 then father a else mother b) then 1 / 4 else 0

/-- Founder prior or parental transmission factor in the pedigree genotype distribution. -/
noncomputable def genotypeFactor {n : ℕ} (P : Pedigree n)
    (founder : Fin n → PMF Genotype) (x : Fin n → Genotype) (j : Fin n) : ℝ≥0∞ :=
  match P.parents j with
  | none => founder j (x j)
  | some parents => transmission (x (parents 0)) (x (parents 1)) (x j)

/-- An unobserved phenotype, right censoring, or an exact diagnosis age. -/
inductive OnsetObservation where
  | unobserved
  | diseaseFree (age : ℝ≥0)
  | diagnosed (age : ℝ≥0)

/-- Known genotypes and relatives' onset observations. The individual's disease-free age is
    supplied separately. -/
structure FamilyHistory (n : ℕ) (i : Fin n) where
  genotypes : Fin n → Option Genotype
  onsets : {j : Fin n // j ≠ i} → OnsetObservation

/-- Likelihood of an observed genotype, or no genotype information. -/
noncomputable def genotypeEvidence (known : Option Genotype) (g : Genotype) : ℝ≥0∞ :=
  match known with
  | none => 1
  | some observed => if g = observed then 1 else 0

/-- Phenotype likelihood: survival for censoring and density for an exact diagnosis. -/
noncomputable def onsetEvidence (ν : ProbabilityMeasure ℝ≥0∞) (density : ℝ → ℝ≥0∞) :
    OnsetObservation → ℝ≥0∞
  | .unobserved => 1
  | .diseaseFree age => ν (Ioi (age : ℝ≥0∞))
  | .diagnosed age => density (age : ℝ)

/-- Unnormalized Bayes law of the individual's genotype and onset, obtained from the pedigree
    prior and the independent genotype-specific observation likelihoods. Infinite onset age
    allows an individual never to develop the disease. -/
noncomputable def historyLaw {n : ℕ} (i : Fin n) (q : PMF (Fin n → Genotype))
    (onset : Fin n → Genotype → ProbabilityMeasure ℝ≥0∞)
    (density : Fin n → Genotype → ℝ → ℝ≥0∞) (H : FamilyHistory n i) :
    Measure (Genotype × ℝ≥0∞) :=
  ∑ x : Fin n → Genotype,
    (q x * (∏ j, genotypeEvidence (H.genotypes j) (x j)) *
      ∏ j : {j : Fin n // j ≠ i}, onsetEvidence (onset j.1 (x j.1))
        (density j.1 (x j.1)) (H.onsets j)) •
      (Measure.dirac (x i)).prod (onset i (x i) : Measure ℝ≥0∞)

/-- Being disease-free at a finite age. -/
def unaffected (t : ℝ) : Set (Genotype × ℝ≥0∞) :=
  {z | ENNReal.ofReal t < z.2}

/-- Survival is the tail probability of an onset law. -/
noncomputable def survival (ν : Measure ℝ≥0∞) (t : ℝ) : ℝ :=
  ν.real (Ioi (ENNReal.ofReal t))

/-- Carrier probability under a joint genotype/onset law. -/
noncomputable def carrierProbability (ν : Measure (Genotype × ℝ≥0∞)) : ℝ :=
  ν.real {z | z.1 ≠ (fun _ => false)}

/-- A nonnegative hazard whose survival-weighted density accounts for the loss of survival
    from age `τ`. This integral formulation allows piecewise hazards. -/
def HasHazardFrom (S hazard : ℝ → ℝ) (τ : ℝ) : Prop :=
  (∀ t ≥ τ, 0 ≤ hazard t) ∧
    ∀ t ≥ τ, IntervalIntegrable (fun u => S u * hazard u) volume τ t ∧
      S τ - S t = ∫ u in τ..t, S u * hazard u

private lemma measurableSet_unaffected (t : ℝ) : MeasurableSet (unaffected t) :=
  measurableSet_Ioi.preimage measurable_snd

private lemma unaffected_antitone : Antitone unaffected := by
  intro s t hst z hz
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hst) hz

private lemma historyLaw_tails {n : ℕ} (i : Fin n) (q : PMF (Fin n → Genotype))
    (onset : Fin n → Genotype → ProbabilityMeasure ℝ≥0∞)
    (density : Fin n → Genotype → ℝ → ℝ≥0∞) (H : FamilyHistory n i)
    (ν₀ ν₁ : ProbabilityMeasure ℝ≥0∞)
    (hcarrier : ∀ g, onset i g = if g = (fun _ => false) then ν₀ else ν₁) :
    ∃ a b : ℝ≥0∞,
      (∀ t, historyLaw i q onset density H (unaffected t) =
        a * ν₁ (Ioi (ENNReal.ofReal t)) + b * ν₀ (Ioi (ENNReal.ofReal t))) ∧
      (∀ t, historyLaw i q onset density H
        (unaffected t ∩ {z | z.1 ≠ (fun _ => false)}) =
        a * ν₁ (Ioi (ENNReal.ofReal t))) := by
  classical
  let c := fun x : Fin n → Genotype =>
    q x * (∏ j, genotypeEvidence (H.genotypes j) (x j)) *
      ∏ j : {j : Fin n // j ≠ i}, onsetEvidence (onset j.1 (x j.1))
        (density j.1 (x j.1)) (H.onsets j)
  let a := ∑ x, if x i = (fun _ => false) then 0 else c x
  let b := ∑ x, if x i = (fun _ => false) then c x else 0
  have heval (B : Set Genotype) (t : ℝ) :
      historyLaw i q onset density H (B ×ˢ Ioi (ENNReal.ofReal t)) =
        ∑ x, c x * (if x i ∈ B then 1 else 0) *
          (onset i (x i)) (Ioi (ENNReal.ofReal t)) := by
    simp only [historyLaw, ← Measure.sum_fintype, Measure.sum_apply_of_countable, tsum_fintype,
      smul_apply, smul_eq_mul, Measure.prod_prod]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Measure.dirac_apply' _ (Set.to_countable B).measurableSet]
    simp only [Set.indicator_apply, Pi.one_apply]
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact (mul_assoc (c x) _ _).symm
  have hu (t : ℝ) : unaffected t = univ ×ˢ Ioi (ENNReal.ofReal t) := by
    ext z
    simp [unaffected]
  have hc (t : ℝ) : unaffected t ∩ {z | z.1 ≠ (fun _ => false)} =
      {g | g ≠ (fun _ => false)} ×ˢ Ioi (ENNReal.ofReal t) := by
    ext z
    simp only [unaffected, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioi]
    exact and_comm
  refine ⟨a, b, ?_, ?_⟩
  · intro t
    rw [hu, heval]
    simp only [a, b, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [hcarrier]
    by_cases h : x i = (fun _ => false) <;> simp [h]
  · intro t
    rw [hc, heval]
    simp only [a, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [hcarrier]
    by_cases h : x i = (fun _ => false) <;> simp [h]

private lemma posterior_formulas (μ : Measure (Genotype × ℝ≥0∞))
    (ν₀ ν₁ : ProbabilityMeasure ℝ≥0∞) (a b : ℝ≥0∞)
    (htail : ∀ t, μ (unaffected t) =
      a * ν₁ (Ioi (ENNReal.ofReal t)) + b * ν₀ (Ioi (ENNReal.ofReal t)))
    (hctail : ∀ t, μ (unaffected t ∩ {z | z.1 ≠ (fun _ => false)}) =
      a * ν₁ (Ioi (ENNReal.ofReal t)))
    (τ : ℝ) (hμ : 0 < μ.real (unaffected τ))
    (hS₀ : 0 < survival ν₀ τ) (hS₁ : 0 < survival ν₁ τ) :
    let Q := cond μ (unaffected τ)
    let π := carrierProbability Q
    let S := survival (Q.map Prod.snd)
    π ∈ Icc 0 1 ∧
      (∀ t ≥ τ, S t = π * (survival ν₁ t / survival ν₁ τ) +
        (1 - π) * (survival ν₀ t / survival ν₀ τ)) ∧
      (∀ t ≥ τ, carrierProbability (cond Q (unaffected t)) =
        π * (survival ν₁ t / survival ν₁ τ) / S t) := by
  classical
  dsimp only
  let Q := cond μ (unaffected τ)
  let π := carrierProbability Q
  let S := survival (Q.map Prod.snd)
  let d := μ.real (unaffected τ)
  have hd : d ≠ 0 := ne_of_gt hμ
  have hf : μ (unaffected τ) ≠ ∞ :=
    ne_of_lt (ENNReal.toReal_pos_iff.mp hμ).2
  have hz : μ (unaffected τ) ≠ 0 :=
    ne_of_gt (ENNReal.toReal_pos_iff.mp hμ).1
  have : IsProbabilityMeasure Q := cond_isProbabilityMeasure_of_finite hz hf
  have hreal (t : ℝ) (ht : τ ≤ t) : μ.real (unaffected t) =
      a.toReal * survival ν₁ t + b.toReal * survival ν₀ t := by
    have htf : μ (unaffected t) ≠ ∞ :=
      ne_top_of_le_ne_top hf (measure_mono (unaffected_antitone ht))
    rw [htail] at htf
    rw [Measure.real, htail, ENNReal.toReal_add
      (ENNReal.add_ne_top.mp htf).1 (ENNReal.add_ne_top.mp htf).2,
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    rfl
  have hdval : d = a.toReal * survival ν₁ τ + b.toReal * survival ν₀ τ :=
    hreal τ le_rfl
  have hπ : π = a.toReal * survival ν₁ τ / d := by
    dsimp [π, Q, carrierProbability]
    rw [Measure.real, cond_apply (measurableSet_unaffected τ), hctail,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul]
    change d⁻¹ * (a.toReal * survival ν₁ τ) = a.toReal * survival ν₁ τ / d
    ring
  have hS (t : ℝ) (ht : τ ≤ t) : S t = μ.real (unaffected t) / d := by
    dsimp [S, Q, survival]
    rw [Measure.real, Measure.map_apply measurable_snd measurableSet_Ioi]
    change (cond μ (unaffected τ) (unaffected t)).toReal = _
    rw [cond_apply (measurableSet_unaffected τ),
      inter_eq_right.mpr (unaffected_antitone ht), ENNReal.toReal_mul,
      ENNReal.toReal_inv]
    change d⁻¹ * μ.real (unaffected t) = μ.real (unaffected t) / d
    ring
  have hQct (t : ℝ) (ht : τ ≤ t) :
      Q.real (unaffected t ∩ {z | z.1 ≠ (fun _ => false)}) =
        a.toReal * survival ν₁ t / d := by
    dsimp [Q]
    rw [Measure.real, cond_apply (measurableSet_unaffected τ),
      ← inter_assoc, inter_eq_right.mpr (unaffected_antitone ht), hctail,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul]
    change d⁻¹ * (a.toReal * survival ν₁ t) = a.toReal * survival ν₁ t / d
    ring
  refine ⟨⟨measureReal_nonneg, measureReal_le_one⟩, ?_, ?_⟩
  · intro t ht
    change S t = π * _ + (1 - π) * _
    have hcompl : 1 - π = b.toReal * survival ν₀ τ / d := by
      rw [hπ]
      field_simp [hd]
      linarith [hdval]
    rw [hS t ht, hreal t ht, hcompl, hπ]
    field_simp [hd, ne_of_gt hS₀, ne_of_gt hS₁]
  · intro t ht
    change (cond Q (unaffected t)).real {z | z.1 ≠ (fun _ => false)} =
      π * (survival ν₁ t / survival ν₁ τ) / S t
    rw [Measure.real, cond_apply (measurableSet_unaffected t),
      ENNReal.toReal_mul, ENNReal.toReal_inv]
    change (Q.real (unaffected t))⁻¹ *
      Q.real (unaffected t ∩ {z | z.1 ≠ (fun _ => false)}) = _
    have hQS : Q.real (unaffected t) = S t := by
      dsimp [S, survival]
      change (Q (unaffected t)).toReal =
        ((Q.map Prod.snd) (Ioi (ENNReal.ofReal t))).toReal
      rw [Measure.map_apply measurable_snd measurableSet_Ioi]
      rfl
    rw [hQS, hQct t ht, hπ]
    have hn : a.toReal * survival ν₁ t / d =
        (a.toReal * survival ν₁ τ / d) * (survival ν₁ t / survival ν₁ τ) := by
      field_simp [hd, ne_of_gt hS₁]
    rw [← hn]
    ring

private lemma mixture_hazard (S S₀ S₁ hazard₀ hazard₁ : ℝ → ℝ) (τ π : ℝ)
    (hπ : π ∈ Icc 0 1) (hS₀ : 0 < S₀ τ) (hS₁ : 0 < S₁ τ)
    (hn₀ : ∀ t ≥ τ, 0 ≤ S₀ t) (hn₁ : ∀ t ≥ τ, 0 ≤ S₁ t)
    (hmix : ∀ t ≥ τ, S t = π * (S₁ t / S₁ τ) + (1 - π) * (S₀ t / S₀ τ))
    (hhazard₀ : HasHazardFrom S₀ hazard₀ τ) (hhazard₁ : HasHazardFrom S₁ hazard₁ τ) :
    ∃ hazard : ℝ → ℝ, HasHazardFrom S hazard τ ∧
      (∀ t ≥ τ, hazard t = (1 / S t) *
        (π * (S₁ t / S₁ τ) * hazard₁ t + (1 - π) * (S₀ t / S₀ τ) * hazard₀ t)) := by
  let c₁ := π / S₁ τ
  let c₀ := (1 - π) / S₀ τ
  let hazard := fun t => (c₁ * S₁ t * hazard₁ t + c₀ * S₀ t * hazard₀ t) / S t
  have hc₁ : 0 ≤ c₁ := div_nonneg hπ.1 hS₁.le
  have hc₀ : 0 ≤ c₀ := div_nonneg (sub_nonneg.mpr hπ.2) hS₀.le
  have hS (t : ℝ) (ht : τ ≤ t) : S t = c₁ * S₁ t + c₀ * S₀ t := by
    rw [hmix t ht]
    dsimp [c₁, c₀]
    ring
  have hSn (t : ℝ) (ht : τ ≤ t) : 0 ≤ S t := by
    rw [hS t ht]
    exact add_nonneg (mul_nonneg hc₁ (hn₁ t ht)) (mul_nonneg hc₀ (hn₀ t ht))
  have heq (t : ℝ) (ht : τ ≤ t) : S t * hazard t =
      c₁ * (S₁ t * hazard₁ t) + c₀ * (S₀ t * hazard₀ t) := by
    dsimp [hazard]
    by_cases hz : S t = 0
    · have ha : c₁ * S₁ t = 0 := by
        have := hS t ht
        have hb := mul_nonneg hc₀ (hn₀ t ht)
        have ha := mul_nonneg hc₁ (hn₁ t ht)
        linarith
      have hb : c₀ * S₀ t = 0 := by
        have := hS t ht
        have hb := mul_nonneg hc₀ (hn₀ t ht)
        have ha := mul_nonneg hc₁ (hn₁ t ht)
        linarith
      simp only [hz, zero_mul]
      rw [← mul_assoc, ← mul_assoc, ha, hb]
      simp
    · field_simp [hz]
  refine ⟨hazard, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    dsimp [hazard]
    exact div_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg hc₁ (hn₁ t ht)) (hhazard₁.1 t ht))
      (mul_nonneg (mul_nonneg hc₀ (hn₀ t ht)) (hhazard₀.1 t ht))) (hSn t ht)
  · intro t ht
    have h₁ := (hhazard₁.2 t ht).1.const_mul c₁
    have h₀ := (hhazard₀.2 t ht).1.const_mul c₀
    have hi := h₁.add h₀
    refine ⟨?_, ?_⟩
    · apply IntervalIntegrable.congr _ hi
      intro u hu
      rw [uIoc_of_le ht] at hu
      exact (heq u hu.1.le).symm
    · calc
        S τ - S t = c₁ * (S₁ τ - S₁ t) + c₀ * (S₀ τ - S₀ t) := by
          rw [hS τ le_rfl, hS t ht]
          ring
        _ = c₁ * (∫ u in τ..t, S₁ u * hazard₁ u) +
            c₀ * (∫ u in τ..t, S₀ u * hazard₀ u) := by
          rw [(hhazard₁.2 t ht).2, (hhazard₀.2 t ht).2]
        _ = ∫ u in τ..t, c₁ * (S₁ u * hazard₁ u) + c₀ * (S₀ u * hazard₀ u) := by
          rw [intervalIntegral.integral_add h₁ h₀,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ = ∫ u in τ..t, S u * hazard u := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le ht] at hu
          exact (heq u hu.1).symm
  · intro t ht
    dsimp [hazard, c₁, c₀]
    ring

private lemma hazard_ac (S hazard : ℝ → ℝ) (τ t : ℝ) (ht : τ ≤ t)
    (hh : HasHazardFrom S hazard τ) : AbsolutelyContinuousOnInterval S τ t := by
  have hi := (hh.2 t ht).1.absolutelyContinuousOnInterval_intervalIntegral
    (c := τ) (left_mem_uIcc)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => S τ) τ t :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  apply (hc.sub hi).congr
  intro u hu
  rw [uIcc_of_le ht] at hu
  change S τ - (∫ v in τ..u, S v * hazard v) = S u
  linarith [(hh.2 u hu.1).2]

private lemma hazard_ae_deriv (S hazard : ℝ → ℝ) (τ t : ℝ) (ht : τ ≤ t)
    (hh : HasHazardFrom S hazard τ) :
    ∀ᵐ u : ℝ, τ < u → u < t → HasDerivAt S (-(S u * hazard u)) u := by
  filter_upwards [(hh.2 t ht).1.ae_hasDerivAt_integral] with u hu hτu hut
  have hui : u ∈ uIcc τ t := by rw [uIcc_of_le ht]; exact ⟨hτu.le, hut.le⟩
  have hd := (hasDerivAt_const u (S τ)).sub (hu hui τ left_mem_uIcc)
  simp only [zero_sub] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hτu] with v hv
  change S v = S τ - (∫ x in τ..v, S x * hazard x)
  linarith [(hh.2 v hv.le).2]

private lemma hazard_ratio_antitone (S F hazard hF : ℝ → ℝ) (τ c : ℝ)
    (hc : 0 ≤ c) (hFn : ∀ t ≥ τ, 0 ≤ F t) (hSanti : Antitone S)
    (hh : HasHazardFrom S hazard τ) (hhF : HasHazardFrom F hF τ)
    (horder : ∀ t ≥ τ, hazard t ≤ hF t) :
    AntitoneOn (fun t => c * F t / S t) {t | τ ≤ t ∧ 0 < S t} := by
  intro s hs t ht hst
  have hsub : uIcc s t ⊆ uIcc τ t := by
    rw [uIcc_of_le hst, uIcc_of_le ht.1]
    intro u hu
    exact ⟨hs.1.trans hu.1, hu.2⟩
  have hSac := (hazard_ac S hazard τ t ht.1 hh).mono hsub
  have hFac := (hazard_ac F hF τ t ht.1 hhF).mono hsub
  have hinv : ContDiffOn ℝ 1 (fun x : ℝ => x⁻¹) (Icc (S t) (S s)) :=
    contDiffOn_id.inv (fun x hx => ne_of_gt (ht.2.trans_le hx.1))
  obtain ⟨K, hK⟩ := hinv.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hmaps : MapsTo S (uIcc s t) (Icc (S t) (S s)) := by
    intro u hu
    rw [uIcc_of_le hst] at hu
    exact ⟨hSanti hu.2, hSanti hu.1⟩
  have hac : AbsolutelyContinuousOnInterval (fun u => c * F u / S u) s t := by
    simpa only [Function.comp_apply, div_eq_mul_inv] using
      (hFac.const_mul c).fun_mul (hK.comp_absolutelyContinuousOnInterval hmaps hSac)
  have hderiv : ∀ᵐ u : ℝ, u ∈ Ioo s t → deriv (fun v => c * F v / S v) u ≤ 0 := by
    filter_upwards [hazard_ae_deriv S hazard τ t ht.1 hh,
      hazard_ae_deriv F hF τ t ht.1 hhF] with u huS huF hu
    have hτu : τ < u := hs.1.trans_lt hu.1
    have hSu : 0 < S u := ht.2.trans_le (hSanti hu.2.le)
    have hd := (HasDerivAt.const_mul c (huF hτu hu.2)).div (huS hτu hu.2) (ne_of_gt hSu)
    change deriv ((fun v => c * F v) / S) u ≤ 0
    rw [hd.deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hn := mul_nonneg hc (hFn u hτu.le)
    have ho := horder u hτu.le
    nlinarith [mul_nonneg (mul_nonneg hn hSu.le) (sub_nonneg.mpr ho)]
  have hi : (∫ u in s..t, deriv (fun v => c * F v / S v) u) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hst]
    apply integral_nonpos_of_ae
    apply (ae_restrict_iff' measurableSet_Ioc).2
    filter_upwards [hderiv, (show ∀ᵐ u : ℝ ∂volume, u ≠ t from by simp [ae_iff])] with u hu hut hui
    exact hu ⟨hui.1, lt_of_le_of_ne hui.2 hut⟩
  rw [hac.integral_deriv_eq_sub] at hi
  linarith

/-- Posterior survival and hazard of a possible carrier in a finite Mendelian pedigree.
    Independent founder genotypes and Mendelian transmission give the genotype prior.
    Onset ages are conditionally independent given genotypes, with each onset law depending
    only on its own genotype. All carrier genotypes of the individual share one onset law.

    Family-history likelihoods use density values for exact diagnosis ages and survival
    probabilities for right censoring, as in the source. For a diagnosed relative, `hdensity`
    identifies the specified measurable density with the finite part of the onset law; a mass
    at infinite onset is permitted. Thus exact histories need not have positive event
    probability. `hH` requires finite positive likelihood including survival to `τ`, and the two
    component survivals at `τ` are positive so that the conditional ratios are defined.
    For each such history, `π` is the carrier probability of the individual given the family history
    and survival to `τ`; it lies in `[0, 1]`. At every age `t ≥ τ` the posterior survival is
    `S t = π * (S₁ t / S₁ τ) + (1 - π) * (S₀ t / S₀ τ)`, the `π`-mixture of the two component
    survivals conditioned on survival to `τ`, and `S` has a hazard from `τ` (in the sense of
    `HasHazardFrom`) equal at every `t ≥ τ` to
    `(1 / S t) * (π * (S₁ t / S₁ τ) * hazard₁ t + (1 - π) * (S₀ t / S₀ τ) * hazard₀ t)`.

    Hazards are characterized by their survival-weighted densities. At ages where the posterior
    survival `S t` is zero, that division gives the zero extension. Only at ages `t ≥ τ` with
    `S t > 0` is the updated carrier probability `w t` given by the carrier-weight formula and
    the posterior hazard the `w`-mixture of the component hazards; when the carrier hazard
    dominates the non-carrier hazard, `w` is nonincreasing on those ages.

    Source: G. Nuel, A. Lefebvre and O. Bouaziz, "Computing individual risks based on family
    history in genetic disease in the presence of competing risks", Computational and
    Mathematical Methods in Medicine 2017 (2017), 9193630, Section 2.1, Equation (1),
    Section 2.2, Theorem 1, Section 2.3, Theorem 2, Equations (9)–(10), and Appendix B,
    Equations (B.2) and (B.5), https://doi.org/10.1155/2017/9193630. -/
public theorem posterior_survival_hazard
    {n : ℕ} (P : Pedigree n) (i : Fin n) (founder : Fin n → PMF Genotype)
    (q : PMF (Fin n → Genotype))
    (hgenotype : ∀ x, q x = ∏ j, genotypeFactor P founder x j)
    (onset : Fin n → Genotype → ProbabilityMeasure ℝ≥0∞)
    (density : Fin n → Genotype → ℝ → ℝ≥0∞) (H : FamilyHistory n i)
    (hdensity : ∀ j : {j : Fin n // j ≠ i}, ∀ age,
      H.onsets j = .diagnosed age → ∀ g,
        Measurable (density j.1 g) ∧
        ((onset j.1 g : Measure ℝ≥0∞).restrict {a | a ≠ ∞}).map ENNReal.toReal =
          volume.withDensity (density j.1 g))
    (ν₀ ν₁ : ProbabilityMeasure ℝ≥0∞)
    (hcarrier : ∀ g, onset i g = if g = (fun _ => false) then ν₀ else ν₁)
    (τ : ℝ) (hτ : 0 ≤ τ) (hazard₀ hazard₁ : ℝ → ℝ)
    (hS₀ : 0 < survival ν₀ τ) (hS₁ : 0 < survival ν₁ τ)
    (hhazard₀ : HasHazardFrom (survival ν₀) hazard₀ τ)
    (hhazard₁ : HasHazardFrom (survival ν₁) hazard₁ τ)
    (hH : 0 < (historyLaw i q onset density H).real (unaffected τ)) :
    let Q := cond (historyLaw i q onset density H) (unaffected τ)
    let π := carrierProbability Q
    let S := survival (Q.map Prod.snd)
    let S₀ := survival ν₀
    let S₁ := survival ν₁
    let w := fun t => carrierProbability (cond Q (unaffected t))
    π ∈ Icc 0 1 ∧
    (∀ t ≥ τ, S t = π * (S₁ t / S₁ τ) + (1 - π) * (S₀ t / S₀ τ)) ∧
    ∃ hazard : ℝ → ℝ, HasHazardFrom S hazard τ ∧
      (∀ t ≥ τ, hazard t = (1 / S t) *
        (π * (S₁ t / S₁ τ) * hazard₁ t + (1 - π) * (S₀ t / S₀ τ) * hazard₀ t)) ∧
      (∀ t ≥ τ, 0 < S t → w t = π * (S₁ t / S₁ τ) / S t) ∧
      (∀ t ≥ τ, 0 < S t → hazard t = w t * hazard₁ t + (1 - w t) * hazard₀ t) ∧
      ((∀ t ≥ τ, hazard₀ t ≤ hazard₁ t) → AntitoneOn w {t | τ ≤ t ∧ 0 < S t})
    := by
  classical
  have _ := hgenotype
  have _ := hdensity
  have _ := hτ
  dsimp only
  rcases historyLaw_tails i q onset density H ν₀ ν₁ hcarrier with ⟨a, b, htail, hctail⟩
  rcases posterior_formulas (historyLaw i q onset density H) ν₀ ν₁ a b htail hctail
    τ hH hS₀ hS₁ with ⟨hπ, hmix, hw⟩
  rcases mixture_hazard (survival ((cond (historyLaw i q onset density H)
      (unaffected τ)).map Prod.snd)) (survival ν₀) (survival ν₁) hazard₀ hazard₁
    τ _ hπ hS₀ hS₁ (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg)
    hmix hhazard₀ hhazard₁ with ⟨hazard, hhazard, hformula⟩
  refine ⟨hπ, hmix, hazard, hhazard, hformula, ?_, ?_, ?_⟩
  · intro t ht hpos
    exact hw t ht
  · intro t ht hpos
    let S := survival ((cond (historyLaw i q onset density H) (unaffected τ)).map Prod.snd)
    let π := carrierProbability (cond (historyLaw i q onset density H) (unaffected τ))
    let w := carrierProbability (cond (cond (historyLaw i q onset density H)
      (unaffected τ)) (unaffected t))
    let A := π * (survival ν₁ t / survival ν₁ τ)
    let B := (1 - π) * (survival ν₀ t / survival ν₀ τ)
    change 0 < S t at hpos
    have hS : S t = A + B := hmix t ht
    have hwa : w = A / S t := hw t ht
    have hwb : 1 - w = B / S t := by
      rw [hwa]
      field_simp [ne_of_gt hpos]
      linarith [hS]
    change hazard t = w * hazard₁ t + (1 - w) * hazard₀ t
    rw [hwb, hwa, hformula t ht]
    change (1 / S t) * (A * hazard₁ t + B * hazard₀ t) =
      (A / S t) * hazard₁ t + (B / S t) * hazard₀ t
    ring
  · intro horder
    let Q := cond (historyLaw i q onset density H) (unaffected τ)
    let S := survival (Q.map Prod.snd)
    let π := carrierProbability Q
    have hSanti : Antitone S := by
      intro u v huv
      refine measureReal_mono (Ioi_subset_Ioi (ENNReal.ofReal_le_ofReal huv)) ?_
      rw [Measure.map_apply measurable_snd measurableSet_Ioi]
      exact measure_ne_top Q _
    have hlambda : ∀ t ≥ τ, hazard t ≤ hazard₁ t := by
      intro t ht
      let A := π * (survival ν₁ t / survival ν₁ τ)
      let B := (1 - π) * (survival ν₀ t / survival ν₀ τ)
      have hB : 0 ≤ B := mul_nonneg (sub_nonneg.mpr hπ.2)
        (div_nonneg measureReal_nonneg hS₀.le)
      have hS : S t = A + B := hmix t ht
      have hSn : 0 ≤ S t := measureReal_nonneg
      by_cases hz : S t = 0
      · have hf : hazard t = 0 := by
          rw [hformula t ht]
          change 1 / S t * _ = 0
          simp [hz]
        rw [hf]
        exact hhazard₁.1 t ht
      · have hpos : 0 < S t := lt_of_le_of_ne hSn (Ne.symm hz)
        calc
          hazard t = (A * hazard₁ t + B * hazard₀ t) / S t := by
            rw [hformula t ht]
            change 1 / S t * (A * hazard₁ t + B * hazard₀ t) = _
            ring
          _ ≤ hazard₁ t := (div_le_iff₀ hpos).2 (by
            rw [hS]
            nlinarith [mul_nonneg hB (sub_nonneg.mpr (horder t ht))])
    have hr := hazard_ratio_antitone S (survival ν₁) hazard hazard₁ τ
      (π / survival ν₁ τ) (div_nonneg hπ.1 hS₁.le)
      (fun _ _ => measureReal_nonneg) hSanti hhazard hhazard₁ hlambda
    intro u hu v hv huv
    dsimp only
    rw [hw u hu.1, hw v hv.1]
    convert hr hu hv huv using 1 <;> ring

end WantedExt.Biology.PosteriorSurvivalHazardWanted
