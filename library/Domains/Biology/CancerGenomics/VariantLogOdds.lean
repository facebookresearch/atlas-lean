/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.ReadMixtureContamination
public import Domains.Biology.CancerGenomics.VariantPanelFalsePositives
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.EReal.Basic

/-!
# Tumor observation likelihood at a specified allele fraction

At one site, a molecule carries the alternate allele with probability `f`. Conditional on a
base-call error, each of the three other calls is equally likely. The likelihood is a product
of mixtures, one per independent observation, not a mixture of two whole-sample likelihoods.
The null is the same model at zero fraction (or at a specified contamination fraction).

The sensitivity formula is the probability that the alternate count is **at least the first
passing count**. It is not in general the probability that the score **at the observed count**
passes: larger counts need not pass. The events coincide if the passing counts form an upper set.

Source: K. Cibulskis et al., *Sensitive detection of somatic point mutations in impure and
heterogeneous cancer samples*, Nature Biotechnology 31 (2013), 213–219, Online Methods,
“Variant detection” and “Sensitivity calculation”. <https://doi.org/10.1038/nbt.2514>
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.VariantLogOdds

open Domains.Biology.StatisticalGenetics.ReadMixtureContamination
open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal

/-- Mass of a single call, marginalizing the molecule label and the error indicator.
`Site` supplies distinct reference and alternate labels and one Phred quality per read. -/
def callMass (s : Site) (f : I) (i : Fin s.depth) (b : Fin 4) : ℝ :=
  ∑ err : Bool, ((f : ℝ) * alleleCallProb s.alt err b +
    (1 - (f : ℝ)) * alleleCallProb s.ref err b) * errorProb (s.quality i) err

/-- Let `f` be the alternate fraction and `e = 10^(-qᵢ/10)` the error probability for read `i`.
The probability of its called label `b` is `f * (e/3) + (1-f) * (1-e)` for the reference,
`f * (1-e) + (1-f) * (e/3)` for the alternate, and `e/3` for each of the other two labels. -/
theorem callMass_eq (s : Site) (f : I) (i : Fin s.depth) (b : Fin 4) :
    let e := phredErrorProb (s.quality i)
    callMass s f i b = if b = s.ref then (f : ℝ) * (e / 3) + (1 - f) * (1 - e)
      else if b = s.alt then (f : ℝ) * (1 - e) + (1 - f) * (e / 3) else e / 3 := by
  dsimp only
  by_cases hr : b = s.ref <;> by_cases ha : b = s.alt
  · exact (s.ref_ne_alt (hr.symm.trans ha)).elim
  all_goals
    simp [callMass, alleleCallProb, errorProb, hr, ha, s.ref_ne_alt, s.ref_ne_alt.symm]
    ring

/-- Independent-read likelihood at fixed depth, conditional on the observed qualities. -/
def likelihood (s : Site) (f : I) (b : Fin s.depth → Fin 4) : ℝ :=
  ∏ i, callMass s f i (b i)

theorem likelihood_nonneg (s : Site) (f : I) (b : Fin s.depth → Fin 4) :
    0 ≤ likelihood s f b :=
  prod_nonneg fun _ _ ↦ sum_nonneg fun err _ ↦ mul_nonneg
    (add_nonneg (mul_nonneg f.2.1 (alleleCallProb_nonneg _ _ _))
      (mul_nonneg (sub_nonneg.mpr f.2.2) (alleleCallProb_nonneg _ _ _)))
    (errorProb_nonneg _ err)

/-- The likelihood sums to one over the entire vector of labeled observations, even at zero
coverage or endpoint allele fractions. -/
theorem sum_likelihood (s : Site) (f : I) : ∑ b, likelihood s f b = 1 := by
  unfold likelihood
  rw [← Fintype.prod_sum (callMass s f)]
  refine prod_eq_one fun i _ ↦ ?_
  simp only [callMass]
  rw [sum_comm]
  simp only [← sum_mul, sum_add_distrib, ← mul_sum, sum_alleleCallProb, mul_one,
    add_sub_cancel, one_mul, sum_errorProb]

/-- Every observation vector has positive mass at every allele fraction if all qualities
are strictly positive. At quality zero a correct call can instead have mass zero. -/
theorem likelihood_pos (s : Site) (f : I) (b : Fin s.depth → Fin 4)
    (hq : ∀ i, 0 < s.quality i) : 0 < likelihood s f b := by
  refine prod_pos fun i _ ↦ ?_
  have he : 0 < phredErrorProb (s.quality i) := Real.rpow_pos_of_pos (by norm_num) _
  have he' : phredErrorProb (s.quality i) < 1 := by
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
      have h : (0 : ℝ) < s.quality i := hq i
      linarith)
  have hmix {a z : ℝ} (ha : 0 < a) (hz : 0 < z) : 0 < (f : ℝ) * a + (1 - f) * z := by
    rcases f.2.1.eq_or_lt with h | h
    · simpa [← h] using hz
    · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.mpr f.2.2) hz.le)
  rw [callMass_eq]
  split_ifs <;> first | apply hmix <;> linarith | linarith

/-- Base-ten log likelihood ratio for two nonnegative masses. One-sided zeros are signed
infinities; `none` means that both models give the observation zero mass. -/
def logEvidence (a z : ℝ≥0) : Option EReal :=
  if a.val = 0 then (if z.val = 0 then none else some ⊥)
  else if z.val = 0 then some ⊤ else some (Real.logb 10 (a.val / z.val) : ℝ)

/-- Tumor variant log-odds at the specified allele fraction `f`. The denominator is the
reference-only likelihood by default; `baseline` replaces zero by a contamination fraction.
No prior odds enter this score. -/
def tumorLOD (s : Site) (f : I) (b : Fin s.depth → Fin 4) (baseline : I := 0) : Option EReal :=
  logEvidence ⟨likelihood s f b, likelihood_nonneg ..⟩
    ⟨likelihood s baseline b, likelihood_nonneg ..⟩

/-- Let `L_f` and `L_baseline` be the positive likelihoods at the two fractions. For prior
probability `0 < prior < 1` and odds threshold `0 < δ`, the posterior odds
`(L_f / L_baseline) * (prior / (1-prior))` are at least `δ` if and only if the tumor score is
finite and at least `log₁₀ δ - log₁₀ (prior / (1-prior))`. Equality suffices. -/
theorem posterior_odds_iff (s : Site) (f baseline : I) (b : Fin s.depth → Fin 4)
    {prior δ : ℝ} (hp : prior ∈ Set.Ioo 0 1) (hδ : 0 < δ)
    (ha : 0 < likelihood s f b) (hz : 0 < likelihood s baseline b) :
    δ ≤ (likelihood s f b / likelihood s baseline b) * (prior / (1 - prior)) ↔
      ∃ v : ℝ, tumorLOD s f b baseline = some (v : EReal) ∧
        Real.logb 10 δ - Real.logb 10 (prior / (1 - prior)) ≤ v := by
  have hratio := div_pos ha hz
  have hodds := div_pos hp.1 (sub_pos.mpr hp.2)
  simp only [tumorLOD, logEvidence, ite_eq_right ha.ne', ite_eq_right hz.ne',
    Option.some.injEq, EReal.coe_eq_coe_iff, exists_eq_left']
  rw [← Real.logb_le_logb (by norm_num : (1 : ℝ) < 10) hδ (mul_pos hratio hodds),
    Real.logb_mul hratio.ne' hodds.ne', sub_le_iff_le_add]

/-- For posterior odds two and a prior of one in a million (one third of three in a
million), the exact threshold is `log₁₀(1999998)`. -/
theorem default_threshold :
    Real.logb 10 2 - Real.logb 10 ((1 / 1000000 : ℝ) / (1 - 1 / 1000000)) =
      Real.logb 10 1999998 := by
  rw [← Real.logb_div (by norm_num) (by norm_num)]
  norm_num

/-- The default threshold rounds to 6.3 at one decimal place. The strict bounds are proved
by comparing twentieth powers, rather than treating a decimal approximation as exact. -/
theorem default_threshold_bounds :
    (6.25 : ℝ) < Real.logb 10 1999998 ∧ Real.logb 10 1999998 < 6.35 := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  have h₁ := Real.logb_lt_logb (b := 10) h10 (x := (10 : ℝ) ^ 125) (by positivity)
    (y := (1999998 : ℝ) ^ 20) (by norm_num)
  have h₂ := Real.logb_lt_logb (b := 10) h10 (x := (1999998 : ℝ) ^ 20) (by positivity)
    (y := (10 : ℝ) ^ 127) (by norm_num)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h10] at h₁ h₂
  norm_num at h₁ h₂ ⊢
  constructor <;> linarith

/-- Observed fraction `x/n` at positive coverage, with the count bounded by the depth. -/
def countFraction (n x : ℕ) (hn : 0 < n) (hx : x ≤ n) : I :=
  ⟨(x : ℝ) / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hx)⟩

/-- The plug-in estimate uses observed alternate calls, not an optimization over `f`.
There is no empirical fraction at zero depth. -/
def plugInFraction {n : ℕ} (b : Fin n → Fin 4) (m : Fin 4) (hn : 0 < n) : I :=
  countFraction n (univ.filter fun i ↦ b i = m).card hn (by
    simpa using card_filter_le (univ : Finset (Fin n)) (fun i ↦ b i = m))

/-- Evaluate the plug-in score at each of the three distinct non-reference labels and take
its maximum. `ref.succAbove` enumerates the complement of the reference. Undefined `0/0`
scores do not compete with defined scores; if all three are undefined the result is `none`. -/
def bestPlugInLOD {n : ℕ} (r : Fin 4) (q : Fin n → ℝ≥0) (b : Fin n → Fin 4)
    (hn : 0 < n) (baseline : I := 0) : Option EReal :=
  (univ.sup (α := WithBot EReal) fun j : Fin 3 ↦ tumorLOD
    ⟨r, r.succAbove j, r.ne_succAbove j, n, q⟩ (plugInFraction b (r.succAbove j) hn)
    b baseline)

/-- A defined extended score is reached by the best plug-in alternative exactly when some
non-reference label reaches it. No arbitrary tie-break is part of the statistic. -/
theorem le_bestPlugInLOD_iff {n : ℕ} (r : Fin 4) (q : Fin n → ℝ≥0) (b : Fin n → Fin 4)
    (hn : 0 < n) (c : I) (v : EReal) :
    (v : WithBot EReal) ≤ (bestPlugInLOD r q b hn c : WithBot EReal) ↔
      ∃ (m : Fin 4) (hm : r ≠ m), (v : WithBot EReal) ≤
        (tumorLOD ⟨r, m, hm, n, q⟩ (plugInFraction b m hn) b c : WithBot EReal) := by
  let scores (j : Fin 3) : WithBot EReal := tumorLOD
    ⟨r, r.succAbove j, r.ne_succAbove j, n, q⟩ (plugInFraction b (r.succAbove j) hn) b c
  change (v : WithBot EReal) ≤ univ.sup scores ↔ _
  rw [Finset.le_sup_iff (WithBot.bot_lt_coe v)]
  constructor
  · rintro ⟨j, _, hj⟩
    exact ⟨r.succAbove j, r.ne_succAbove j, hj⟩
  · rintro ⟨m, hm, h⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm.symm
    exact ⟨j, mem_univ _, h⟩

/-- Common-quality dataset with `x` alternate calls and all remaining calls reference.
At the plug-in fraction its score is the count score used to choose the sensitivity cutoff.
Likelihoods do not depend on the ordering of these calls. -/
def countLOD (n : ℕ) (hn : 0 < n) (q : ℝ≥0) (x : Fin (n + 1)) : Option EReal :=
  let s : Site := ⟨0, 1, by decide, n, fun _ ↦ q⟩
  tumorLOD s (countFraction n x hn (Nat.le_of_lt_succ x.isLt))
    (fun i ↦ if i.val < x.val then 1 else 0)

/-- The counts whose own plug-in LOD is defined and at least `θ`. This need not be an upper
set in the feasible counts. -/
def passingCounts (n : ℕ) (hn : 0 < n) (q : ℝ≥0) (θ : ℝ) : Set (Fin (n + 1)) :=
  {x | ∃ v ∈ countLOD n hn q x, (θ : EReal) ≤ v}

/-- Least feasible count with a defined score at least `θ`. The sentinel `n + 1` makes the
binomial tail zero when the threshold cannot be reached. -/
def firstPassingCount (n : ℕ) (hn : 0 < n) (q : ℝ≥0) (θ : ℝ) : ℕ := by
  classical
  exact Nat.find (p := fun k ↦ k = n + 1 ∨ ∃ y : Fin (n + 1), y.val = k ∧
    y ∈ passingCounts n hn q θ) ⟨n + 1, Or.inl rfl⟩

/-- Reaching the first passing count means *some* count at most `x` passes, not necessarily
that `x` itself passes. -/
theorem firstPassingCount_le_iff (n : ℕ) (hn : 0 < n) (q : ℝ≥0) (θ : ℝ) (x : Fin (n + 1)) :
    firstPassingCount n hn q θ ≤ x.val ↔ ∃ y : Fin (n + 1), y ≤ x ∧
      ∃ v ∈ countLOD n hn q y, (θ : EReal) ≤ v := by
  classical
  rw [firstPassingCount, Nat.find_le_iff]
  constructor
  · rintro ⟨k, hk, rfl | ⟨y, rfl, h⟩⟩
    · exact (Nat.not_le_of_lt x.isLt hk).elim
    · exact ⟨y, hk, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y.val, hy, Or.inr ⟨y, rfl, h⟩⟩

/-- The observed count passes exactly when it reaches the cutoff **if** the passing counts
are upward closed. This condition is not needed for the binomial tail formula itself. -/
theorem firstPassingCount_le_iff_mem_of_isUpperSet (n : ℕ) (hn : 0 < n) (q : ℝ≥0) (θ : ℝ)
    (h : IsUpperSet (passingCounts n hn q θ)) (x : Fin (n + 1)) :
    firstPassingCount n hn q θ ≤ x.val ↔ x ∈ passingCounts n hn q θ := by
  rw [firstPassingCount_le_iff]
  exact ⟨fun ⟨_, hy, hp⟩ ↦ h hy hp, fun hp ↦ ⟨x, le_rfl, hp⟩⟩

/-- If no feasible count reaches the threshold, the cutoff lies just above the depth. -/
theorem firstPassingCount_of_no_pass (n : ℕ) (hn : 0 < n) (q : ℝ≥0) (θ : ℝ)
    (h : ∀ y : Fin (n + 1), ∀ v ∈ countLOD n hn q y, ¬ (θ : EReal) ≤ v) :
    firstPassingCount n hn q θ = n + 1 := by
  classical
  apply Nat.le_antisymm
  · unfold firstPassingCount
    exact Nat.find_min' _ (Or.inl rfl)
  · apply Nat.lt_iff_add_one_le.mp
    by_contra! hk
    obtain ⟨y, _, v, hv, hθ⟩ := (firstPassingCount_le_iff n hn q θ (Fin.last n)).mp hk
    exact h y v hv hθ

/-- With alternate fraction `f` and common Phred error probability `e = 10^(-q/10)`, the
worst-case binary model gives alternate-call probability `f * (1-e) + (1-f) * e`. The first
term counts correctly read alternate molecules; the second counts every misread reference
molecule, rather than just one third of those errors as in the four-label observation law. -/
def worstCaseAltRate (f : I) (q : ℝ≥0) : I :=
  let e := phredErrorProb q
  have he := phredErrorProb_nonneg q
  have he' := sub_nonneg.mpr (phredErrorProb_le_one q)
  have hf := f.2.1
  have hf' := sub_nonneg.mpr f.2.2
  ⟨(f : ℝ) * (1 - e) + (1 - f) * e,
    add_nonneg (mul_nonneg hf he') (mul_nonneg hf' he), by
      nlinarith [mul_nonneg hf he, mul_nonneg hf' he']⟩

open MathlibExt.Biology.CancerGenomics.DetectionPower (upperTail)

/-- Count-tail sensitivity at the true fraction `f`: the probability `P(X ≥ k)` in the
worst-case binary model, where `k` is the first count passing the plug-in LOD threshold.
This need not equal `P(X ∈ passingCounts)`: the observed count may exceed `k` without passing. -/
def sensitivity (n : ℕ) (hn : 0 < n) (q : ℝ≥0) (θ : ℝ) (f : I) : ℝ :=
  upperTail n (worstCaseAltRate f q) (firstPassingCount n hn q θ)

/-- For independent Bernoulli alternate-call indicators in the worst-case model, the
probability of reaching the cutoff is the stated count-tail sensitivity. This includes rates zero
and one and an unattainable cutoff. No monotonicity of the plug-in score, or equality with the
probability that the observed count passes, is asserted. -/
theorem probability_reaching_cutoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n) (q : ℝ≥0) (θ : ℝ) (f : I)
    (X : Fin n → Ω → ℕ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hl : ∀ i, HasLaw (X i) (bernoulliMeasure 1 0 (worstCaseAltRate f q)) μ) :
    μ.real {ω | firstPassingCount n hn q θ ≤ ∑ i, X i ω} = sensitivity n hn q θ f := by
  have hB (i : Fin n) : IsBernoulliRV (X i) μ (worstCaseAltRate f q) :=
    ⟨(worstCaseAltRate f q).property, hl i⟩
  rw [sensitivity, VariantPanelFalsePositives.upperTail_eq_binomTail]
  exact (measure_le_sum_eq_poissonBinomialTail hB hi hm _).trans (poissonBinomialTail_const ..)

end Domains.Biology.CancerGenomics.VariantLogOdds
