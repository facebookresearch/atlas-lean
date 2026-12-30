/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.Omnipredictors

/-!
# Bayes omnipredictor (tests)

Concrete checks of `bayes_isOmnipredictor` on a Bernoulli data distribution over a
one-point feature space with squared loss: exact omniprediction (`η = 0`) with two
constant comparators, an approximate (`η = 1`) constant action map, and the empty
comparator class. A further test uses a feature-dependent `Bool` instance with distinct
conditional label means (`3 / 4` and `1 / 4`), a non-constant comparator, and one
concrete risk inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open CSLibExt.MachineLearning.GeneralizationBounds
open CSLibExt.MachineLearning.Omnipredictors

namespace CSLibExtTest.ComputerScience.Omnipredictors

/-- The forecast `1 / 3` as a point of the unit interval. -/
noncomputable def vThird : unitInterval := ⟨1 / 3, by norm_num [Set.mem_Icc]⟩

/-- Data distribution: Bernoulli label with mean `1 / 3` over a one-point feature. -/
noncomputable def testD : Measure (Unit × Bool) :=
  Measure.map (fun y : Bool => ((), y)) (bernoulliMeasure true false vThird)

instance : IsProbabilityMeasure testD := by
  unfold testD
  infer_instance

/-- Bayes forecast: the constant `1 / 3`. -/
noncomputable def testP : Unit → unitInterval := fun _ => vThird

/-- Squared loss against the zero-one label. -/
noncomputable def sqLoss : ℝ → Bool → ℝ :=
  fun t y => (t - (if y then (1 : ℝ) else 0)) ^ 2

/-- Identity post-processing: act the forecast. -/
noncomputable def idK : (ℝ → Bool → ℝ) → unitInterval → ℝ := fun _ v => (v : ℝ)

/-- Constant-zero post-processing. -/
noncomputable def zeroK : (ℝ → Bool → ℝ) → unitInterval → ℝ := fun _ _ => 0

/-- Two constant comparators. -/
noncomputable def testC : Set (Unit → ℝ) := {fun _ => (0 : ℝ), fun _ => (1 : ℝ)}

/-- The label mean under the test distribution is `1 / 3`. -/
theorem testD_label_mean :
    (∫ z, (if z.2 then (1 : ℝ) else 0) ∂testD) = 1 / 3 := by
  have hφ : AEMeasurable (fun y : Bool => ((), y))
      (bernoulliMeasure true false vThird) :=
    (measurable_const.prodMk measurable_id).aemeasurable
  have hSeq : (fun z : Unit × Bool => if z.2 then (1 : ℝ) else 0)
      = {z : Unit × Bool | z.2 = true}.indicator (fun _ => (1 : ℝ)) := by
    funext z
    by_cases hz : z.2 = true
    · rw [Set.indicator_of_mem hz]
      simp [hz]
    · rw [Set.indicator_of_notMem hz]
      simp [hz]
  have hYm : AEStronglyMeasurable
      (fun z : Unit × Bool => if z.2 then (1 : ℝ) else 0) testD := by
    rw [hSeq]
    exact (measurable_const.indicator
      (measurable_snd (measurableSet_singleton true))).aestronglyMeasurable
  have hv3 : (vThird : ℝ) = 1 / 3 := rfl
  unfold testD
  rw [integral_map hφ hYm, integral_bernoulliMeasure]
  simp [hv3]

/-- The constant forecast is Bayes for the test distribution. -/
theorem testD_bayes :
    ∀ᵐ z ∂testD, condExp (MeasurableSpace.comap (Prod.fst : Unit × Bool → Unit) inferInstance)
        testD (fun z => if z.2 then (1 : ℝ) else 0) z = (testP z.1 : ℝ) := by
  have hfst : (Prod.fst : Unit × Bool → Unit) = fun _ => () := by
    funext ⟨⟨⟩, _⟩
    rfl
  have hmU : MeasurableSpace.comap (Prod.fst : Unit × Bool → Unit) inferInstance = ⊥ := by
    rw [hfst]
    exact MeasurableSpace.comap_const ()
  have hce : condExp (MeasurableSpace.comap (Prod.fst : Unit × Bool → Unit) inferInstance) testD
      (fun z => if z.2 then (1 : ℝ) else 0) = fun _ => (1 / 3 : ℝ) := by
    rw [hmU, condExp_bot]
    funext z
    exact testD_label_mean
  rw [hce]
  exact Filter.Eventually.of_forall fun z => rfl

/-- Bernoulli-loss mixture for squared loss. -/
theorem sqLoss_mix (v : unitInterval) (t : ℝ) :
    bernoulliLoss sqLoss v t
      = (v : ℝ) * sqLoss t true + (1 - (v : ℝ)) * sqLoss t false := by
  unfold bernoulliLoss
  rw [integral_bernoulliMeasure]
  simp only [smul_eq_mul]

/-- Squared loss on label `true`. -/
theorem sqLoss_true (t : ℝ) : sqLoss t true = (t - 1) ^ 2 := by
  unfold sqLoss
  simp

/-- Squared loss on label `false`. -/
theorem sqLoss_false (t : ℝ) : sqLoss t false = t ^ 2 := by
  unfold sqLoss
  simp

/-- The forecast is the exact Bernoulli minimizer for squared loss. -/
theorem sqLoss_min (v : unitInterval) (t : ℝ) :
    bernoulliLoss sqLoss v (v : ℝ) ≤ bernoulliLoss sqLoss v t := by
  have hid : bernoulliLoss sqLoss v t
      = bernoulliLoss sqLoss v (v : ℝ) + (t - (v : ℝ)) ^ 2 := by
    simp only [sqLoss_mix, sqLoss_true, sqLoss_false]
    ring
  linarith [hid, sq_nonneg (t - (v : ℝ))]

/-- The extended-real infimum is attained at the forecast. -/
theorem sqLoss_iInf (v : unitInterval) :
    (⨅ t : ℝ, (bernoulliLoss sqLoss v t : EReal))
      = (bernoulliLoss sqLoss v (v : ℝ) : EReal) :=
  le_antisymm (iInf_le _ _) (le_iInf fun t => EReal.coe_le_coe (sqLoss_min v t))

/-- Squared-loss sections are measurable. -/
theorem sqLoss_meas (y : Bool) : Measurable (fun t : ℝ => sqLoss t y) :=
  (measurable_sub_const _).pow_const 2

/-- The identity post-processing is measurable. -/
theorem idK_meas (ℓ : ℝ → Bool → ℝ) : Measurable (idK ℓ) :=
  measurable_subtype_coe

/-- The constant comparators are measurable. -/
theorem testC_meas {c : Unit → ℝ} (hc : c ∈ testC) : Measurable c := by
  unfold testC at hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl
  · exact measurable_const
  · exact measurable_const

/-- Squared loss of any constant action is integrable. -/
theorem sqLoss_integrable (c : ℝ) :
    Integrable (fun z : Unit × Bool => sqLoss c z.2) testD := by
  have hS : MeasurableSet {z : Unit × Bool | z.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  have heq : (fun z : Unit × Bool => sqLoss c z.2)
      = {z : Unit × Bool | z.2 = true}.indicator (fun _ => sqLoss c true)
        + {z : Unit × Bool | z.2 = true}ᶜ.indicator (fun _ => sqLoss c false) := by
    funext z
    simp only [Pi.add_apply]
    by_cases hz : z.2 = true
    · have hmem : z ∉ {z : Unit × Bool | z.2 = true}ᶜ := by simp [hz]
      rw [Set.indicator_of_mem hz, Set.indicator_of_notMem hmem]
      simp [hz]
    · have hmem : z ∈ {z : Unit × Bool | z.2 = true}ᶜ := by simp [hz]
      rw [Set.indicator_of_notMem hz, Set.indicator_of_mem hmem]
      simp [hz]
  rw [heq]
  exact ((integrable_const _).indicator hS).add ((integrable_const _).indicator hS.compl)

/-- Squared loss of a test comparator is integrable. -/
theorem testC_integrable (c : Unit → ℝ) (hc : c ∈ testC) :
    Integrable (fun z : Unit × Bool => sqLoss (c z.1) z.2) testD := by
  unfold testC at hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl
  · have heq : (fun z : Unit × Bool => sqLoss ((fun _ : Unit => (0 : ℝ)) z.1) z.2)
        = fun z => sqLoss (0 : ℝ) z.2 := rfl
    rw [heq]
    exact sqLoss_integrable _
  · have heq : (fun z : Unit × Bool => sqLoss ((fun _ : Unit => (1 : ℝ)) z.1) z.2)
        = fun z => sqLoss (1 : ℝ) z.2 := rfl
    rw [heq]
    exact sqLoss_integrable _

/-- Exact optimality of the identity post-processing with zero error. -/
theorem idK_optimal : ∀ ℓ ∈ ({sqLoss} : Set (ℝ → Bool → ℝ)), ∀ v : unitInterval,
    (bernoulliLoss ℓ v (idK ℓ v) : EReal)
      ≤ (⨅ t : ℝ, (bernoulliLoss ℓ v t : EReal)) + ((0 : ℝ) : EReal) := by
  intro ℓ hℓ v
  simp only [Set.mem_singleton_iff] at hℓ
  subst hℓ
  have hkv : idK sqLoss v = (v : ℝ) := rfl
  rw [hkv, sqLoss_iInf, ← EReal.coe_add, add_zero]

/-- The identity post-processing loss is integrable. -/
theorem idK_integrable : ∀ ℓ ∈ ({sqLoss} : Set (ℝ → Bool → ℝ)),
    Integrable (fun z : Unit × Bool => ℓ (idK ℓ (testP z.1)) z.2) testD := by
  intro ℓ hℓ
  simp only [Set.mem_singleton_iff] at hℓ
  subst hℓ
  have heq : (fun z : Unit × Bool => sqLoss (idK sqLoss (testP z.1)) z.2)
      = fun z => sqLoss (1 / 3 : ℝ) z.2 := rfl
  rw [heq]
  exact sqLoss_integrable _

/-- Exact Bayes omniprediction on the Bernoulli-`1 / 3` test instance. -/
theorem test_bayes_exact :
    IsOmnipredictor testD testP {sqLoss} testC idK 0 := by
  apply bayes_isOmnipredictor
  · exact le_rfl
  · exact measurable_const
  · intro ℓ _
    exact idK_meas ℓ
  · intro c hc
    exact testC_meas hc
  · intro ℓ hℓ y
    simp only [Set.mem_singleton_iff] at hℓ
    subst hℓ
    exact sqLoss_meas y
  · exact testD_bayes
  · exact idK_optimal
  · exact idK_integrable
  · intro ℓ hℓ c hc
    simp only [Set.mem_singleton_iff] at hℓ
    subst hℓ
    exact testC_integrable c hc

/-- The Bayes action beats the constant-zero comparator on the test instance. -/
theorem test_bayes_beats_const :
    risk (fun a z => sqLoss (a z.1) z.2) testD (fun x => idK sqLoss (testP x))
      ≤ risk (fun a z => sqLoss (a z.1) z.2) testD (fun _ => (0 : ℝ)) := by
  obtain ⟨_, hall⟩ := test_bayes_exact
  obtain ⟨_, _, hle⟩ := hall sqLoss (Set.mem_singleton sqLoss)
  have h0mem : (fun _ : Unit => (0 : ℝ)) ∈ testC := by
    unfold testC
    simp
  have h2 : (⨅ c : testC, (risk (fun a z => sqLoss (a z.1) z.2) testD (c : Unit → ℝ) : EReal))
      ≤ (risk (fun a z => sqLoss (a z.1) z.2) testD (fun _ => (0 : ℝ)) : EReal) :=
    iInf_le _ (⟨_, h0mem⟩ : testC)
  have h3 := add_le_add_left h2 ((0 : ℝ) : EReal)
  have h4 : (risk (fun a z => sqLoss (a z.1) z.2) testD (fun x => idK sqLoss (testP x)) : EReal)
      ≤ (risk (fun a z => sqLoss (a z.1) z.2) testD (fun _ => (0 : ℝ)) : EReal) := by
    have h5 := hle.trans h3
    rwa [← EReal.coe_add, add_zero] at h5
  exact EReal.coe_le_coe_iff.mp h4

/-- Risk values on the test instance: Bayes `2 / 9` beats `1 / 3` and `2 / 3`. -/
theorem test_risk_values :
    risk (fun a z => sqLoss (a z.1) z.2) testD (fun x => idK sqLoss (testP x)) = 2 / 9 ∧
    risk (fun a z => sqLoss (a z.1) z.2) testD (fun _ => (0 : ℝ)) = 1 / 3 ∧
    risk (fun a z => sqLoss (a z.1) z.2) testD (fun _ => (1 : ℝ)) = 2 / 3 := by
  have hφ : AEMeasurable (fun y : Bool => ((), y))
      (bernoulliMeasure true false vThird) :=
    (measurable_const.prodMk measurable_id).aemeasurable
  have hv3 : (vThird : ℝ) = 1 / 3 := rfl
  have hcomp : ∀ c : ℝ, (∫ z : Unit × Bool, sqLoss c z.2 ∂testD)
      = (vThird : ℝ) * sqLoss c true + (1 - (vThird : ℝ)) * sqLoss c false := by
    intro c
    unfold testD
    rw [integral_map hφ (sqLoss_integrable c).aestronglyMeasurable,
      integral_bernoulliMeasure]
    simp only [smul_eq_mul]
  have rstar : risk (fun a z => sqLoss (a z.1) z.2) testD (fun x => idK sqLoss (testP x))
      = 2 / 9 := by
    have heq : (fun z : Unit × Bool => sqLoss (idK sqLoss (testP z.1)) z.2)
        = fun z => sqLoss (1 / 3 : ℝ) z.2 := rfl
    have hrisk : risk (fun a z => sqLoss (a z.1) z.2) testD (fun x => idK sqLoss (testP x))
        = ∫ z, sqLoss (idK sqLoss (testP z.1)) z.2 ∂testD := rfl
    rw [hrisk, heq, hcomp, sqLoss_true, sqLoss_false, hv3]
    norm_num
  have rc0 : risk (fun a z => sqLoss (a z.1) z.2) testD (fun _ => (0 : ℝ)) = 1 / 3 := by
    have hrisk : risk (fun a z => sqLoss (a z.1) z.2) testD (fun _ => (0 : ℝ))
        = ∫ z, sqLoss ((fun _ : Unit => (0 : ℝ)) z.1) z.2 ∂testD := rfl
    have heq : (fun z : Unit × Bool => sqLoss ((fun _ : Unit => (0 : ℝ)) z.1) z.2)
        = fun z => sqLoss (0 : ℝ) z.2 := rfl
    rw [hrisk, heq, hcomp, sqLoss_true, sqLoss_false, hv3]
    norm_num
  have rc1 : risk (fun a z => sqLoss (a z.1) z.2) testD (fun _ => (1 : ℝ)) = 2 / 3 := by
    have hrisk : risk (fun a z => sqLoss (a z.1) z.2) testD (fun _ => (1 : ℝ))
        = ∫ z, sqLoss ((fun _ : Unit => (1 : ℝ)) z.1) z.2 ∂testD := rfl
    have heq : (fun z : Unit × Bool => sqLoss ((fun _ : Unit => (1 : ℝ)) z.1) z.2)
        = fun z => sqLoss (1 : ℝ) z.2 := rfl
    rw [hrisk, heq, hcomp, sqLoss_true, sqLoss_false, hv3]
    norm_num
  exact ⟨rstar, rc0, rc1⟩

/-- Approximate Bayes omniprediction with a constant action map (`η = 1`). -/
theorem test_bayes_approx :
    IsOmnipredictor testD testP {sqLoss} testC zeroK 1 := by
  apply bayes_isOmnipredictor
  · norm_num
  · exact measurable_const
  · intro ℓ _
    exact measurable_const
  · intro c hc
    exact testC_meas hc
  · intro ℓ hℓ y
    simp only [Set.mem_singleton_iff] at hℓ
    subst hℓ
    exact sqLoss_meas y
  · exact testD_bayes
  · intro ℓ hℓ v
    simp only [Set.mem_singleton_iff] at hℓ
    subst hℓ
    have hkv : zeroK sqLoss v = (0 : ℝ) := rfl
    rw [hkv, sqLoss_iInf, ← EReal.coe_add]
    refine EReal.coe_le_coe ?_
    have hid0 : bernoulliLoss sqLoss v 0
        = bernoulliLoss sqLoss v (v : ℝ) + ((0 : ℝ) - (v : ℝ)) ^ 2 := by
      simp only [sqLoss_mix, sqLoss_true, sqLoss_false]
      ring
    have hv := Set.mem_Icc.mp v.2
    have hv2 : ((0 : ℝ) - (v : ℝ)) ^ 2 ≤ 1 := by
      nlinarith [hv.1, hv.2]
    rw [hid0]
    linarith [hv2]
  · intro ℓ hℓ
    simp only [Set.mem_singleton_iff] at hℓ
    subst hℓ
    have heq : (fun z : Unit × Bool => sqLoss (zeroK sqLoss (testP z.1)) z.2)
        = fun z => sqLoss (0 : ℝ) z.2 := rfl
    rw [heq]
    exact sqLoss_integrable _
  · intro ℓ hℓ c hc
    simp only [Set.mem_singleton_iff] at hℓ
    subst hℓ
    exact testC_integrable c hc

/-- Bayes omniprediction against no comparators. -/
theorem test_bayes_empty :
    IsOmnipredictor testD testP {sqLoss} ∅ idK 0 := by
  apply bayes_isOmnipredictor
  · exact le_rfl
  · exact measurable_const
  · intro ℓ _
    exact idK_meas ℓ
  · intro c hc
    exact (Set.notMem_empty c hc).elim
  · intro ℓ hℓ y
    simp only [Set.mem_singleton_iff] at hℓ
    subst hℓ
    exact sqLoss_meas y
  · exact testD_bayes
  · exact idK_optimal
  · exact idK_integrable
  · intro ℓ hℓ c hc
    exact (Set.notMem_empty c hc).elim

/-- The forecast `3 / 4` as a point of the unit interval. -/
noncomputable def vThreeFourths : unitInterval := ⟨3 / 4, by norm_num [Set.mem_Icc]⟩

/-- The forecast `1 / 4` as a point of the unit interval. -/
noncomputable def vOneFourth : unitInterval := ⟨1 / 4, by norm_num [Set.mem_Icc]⟩

/-- Coercion of `vThreeFourths` to `ℝ`. -/
theorem vThreeFourths_coe : (vThreeFourths : ℝ) = 3 / 4 := rfl

/-- Coercion of `vOneFourth` to `ℝ`. -/
theorem vOneFourth_coe : (vOneFourth : ℝ) = 1 / 4 := rfl

/-- Feature-dependent data distribution on `Bool × Bool`: uniform features with
`P(y = 1 | x = true) = 3 / 4` and `P(y = 1 | x = false) = 1 / 4`. -/
noncomputable def testDBool : Measure (Bool × Bool) :=
  ENNReal.ofReal (3 / 8) • Measure.dirac (true, true)
    + ENNReal.ofReal (1 / 8) • Measure.dirac (true, false)
    + ENNReal.ofReal (1 / 8) • Measure.dirac (false, true)
    + ENNReal.ofReal (3 / 8) • Measure.dirac (false, false)

instance : IsProbabilityMeasure testDBool := by
  refine ⟨?_⟩
  have hsum : (3 / 8 + 1 / 8 + 1 / 8 + 3 / 8 : ℝ) = 1 := by norm_num
  unfold testDBool
  rw [add_apply, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
    Measure.dirac_apply, Measure.dirac_apply, Measure.dirac_apply, Measure.dirac_apply,
    Set.indicator_of_mem (Set.mem_univ _), Set.indicator_of_mem (Set.mem_univ _),
    Set.indicator_of_mem (Set.mem_univ _), Set.indicator_of_mem (Set.mem_univ _)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (show (0 : ℝ) ≤ 3 / 8 by norm_num)
      (show (0 : ℝ) ≤ 1 / 8 by norm_num),
    ← ENNReal.ofReal_add (show (0 : ℝ) ≤ 3 / 8 + 1 / 8 by norm_num)
      (show (0 : ℝ) ≤ 1 / 8 by norm_num),
    ← ENNReal.ofReal_add (show (0 : ℝ) ≤ 3 / 8 + 1 / 8 + 1 / 8 by norm_num)
      (show (0 : ℝ) ≤ 3 / 8 by norm_num),
    hsum, ENNReal.ofReal_one]

/-- Every real-valued function is integrable against a weighted Dirac atom. -/
theorem integrable_atom (g : Bool × Bool → ℝ) (a : Bool × Bool) (w : ENNReal)
    (hw : w ≠ ⊤) : Integrable g (w • Measure.dirac a) :=
  (integrable_dirac (by simp)).smul_measure hw

/-- Every real-valued function is integrable against `testDBool`. -/
theorem integrable_testDBool (g : Bool × Bool → ℝ) : Integrable g testDBool := by
  unfold testDBool
  exact (((integrable_atom g _ _ ENNReal.ofReal_ne_top).add_measure
    (integrable_atom g _ _ ENNReal.ofReal_ne_top)).add_measure
    (integrable_atom g _ _ ENNReal.ofReal_ne_top)).add_measure
    (integrable_atom g _ _ ENNReal.ofReal_ne_top)

/-- Integral against `testDBool` as an explicit weighted sum over the four atoms. -/
theorem integral_testDBool (g : Bool × Bool → ℝ) :
    ∫ z, g z ∂testDBool = (3 / 8) * g (true, true) + (1 / 8) * g (true, false)
      + (1 / 8) * g (false, true) + (3 / 8) * g (false, false) := by
  have h1 := integrable_atom g (true, true) (ENNReal.ofReal (3 / 8))
    ENNReal.ofReal_ne_top
  have h2 := integrable_atom g (true, false) (ENNReal.ofReal (1 / 8))
    ENNReal.ofReal_ne_top
  have h3 := integrable_atom g (false, true) (ENNReal.ofReal (1 / 8))
    ENNReal.ofReal_ne_top
  have h4 := integrable_atom g (false, false) (ENNReal.ofReal (3 / 8))
    ENNReal.ofReal_ne_top
  unfold testDBool
  rw [integral_add_measure ((h1.add_measure h2).add_measure h3) h4,
    integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 3 / 8 by norm_num),
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 8 by norm_num)]
  simp only [smul_eq_mul]

/-- Bayes forecast on `Bool`: the conditional label mean given the feature. -/
noncomputable def testPBool : Bool → unitInterval :=
  fun x => if x then vThreeFourths else vOneFourth

/-- A feature-varying comparator. -/
noncomputable def flipC : Bool → ℝ := fun x => if x then 1 else 0

/-- Comparators: a constant and a feature-varying one. -/
noncomputable def testCBool : Set (Bool → ℝ) := {fun _ => (0 : ℝ), flipC}

/-- The feature-dependent forecast is Bayes for the `Bool` test distribution. -/
theorem testDBool_bayes :
    ∀ᵐ z ∂testDBool, condExp (MeasurableSpace.comap (Prod.fst : Bool × Bool → Bool) inferInstance)
        testDBool (fun z => if z.2 then (1 : ℝ) else 0) z = (testPBool z.1 : ℝ) := by
  have hm : MeasurableSpace.comap (Prod.fst : Bool × Bool → Bool) inferInstance
      ≤ (inferInstance : MeasurableSpace (Bool × Bool)) :=
    measurable_fst.comap_le
  have key : (fun z : Bool × Bool => (testPBool z.1 : ℝ)) =ᵐ[testDBool]
      condExp (MeasurableSpace.comap (Prod.fst : Bool × Bool → Bool) inferInstance)
        testDBool (fun z => if z.2 then (1 : ℝ) else 0) := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_testDBool _)
    · intro s _ _
      exact (integrable_testDBool _).integrableOn
    · intro s hs _
      obtain ⟨t, -, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
      by_cases hT : true ∈ t <;> by_cases hF : false ∈ t
      · have ht : t = Set.univ := Set.eq_univ_of_forall (fun b => by cases b <;> assumption)
        rw [ht, Set.preimage_univ, setIntegral_univ, setIntegral_univ,
          integral_testDBool, integral_testDBool]
        simp [testPBool, vThreeFourths_coe, vOneFourth_coe]
        norm_num
      · have ht : t = {true} := by
          ext b
          cases b
          · simp [hF]
          · simp [hT]
        have hs_eq : Prod.fst ⁻¹' ({true} : Set Bool)
            = ({(true, true), (true, false)} : Set (Bool × Bool)) := by
          ext ⟨a, b⟩
          cases a <;> cases b <;> simp
        have hm_s : MeasurableSet ({(true, true), (true, false)} : Set (Bool × Bool)) :=
          (measurableSet_singleton _).insert _
        rw [ht, hs_eq, ← integral_indicator hm_s, ← integral_indicator hm_s,
          integral_testDBool, integral_testDBool]
        simp only [Set.indicator_of_mem (show (true, true)
            ∈ ({(true, true), (true, false)} : Set (Bool × Bool)) by simp),
          Set.indicator_of_mem (show (true, false)
            ∈ ({(true, true), (true, false)} : Set (Bool × Bool)) by simp),
          Set.indicator_of_notMem (show (false, true)
            ∉ ({(true, true), (true, false)} : Set (Bool × Bool)) by simp),
          Set.indicator_of_notMem (show (false, false)
            ∉ ({(true, true), (true, false)} : Set (Bool × Bool)) by simp)]
        simp [testPBool, vThreeFourths_coe]
        norm_num
      · have ht : t = {false} := by
          ext b
          cases b
          · simp [hF]
          · simp [hT]
        have hs_eq : Prod.fst ⁻¹' ({false} : Set Bool)
            = ({(false, true), (false, false)} : Set (Bool × Bool)) := by
          ext ⟨a, b⟩
          cases a <;> cases b <;> simp
        have hm_s : MeasurableSet ({(false, true), (false, false)} : Set (Bool × Bool)) :=
          (measurableSet_singleton _).insert _
        rw [ht, hs_eq, ← integral_indicator hm_s, ← integral_indicator hm_s,
          integral_testDBool, integral_testDBool]
        simp only [Set.indicator_of_mem (show (false, true)
            ∈ ({(false, true), (false, false)} : Set (Bool × Bool)) by simp),
          Set.indicator_of_mem (show (false, false)
            ∈ ({(false, true), (false, false)} : Set (Bool × Bool)) by simp),
          Set.indicator_of_notMem (show (true, true)
            ∉ ({(false, true), (false, false)} : Set (Bool × Bool)) by simp),
          Set.indicator_of_notMem (show (true, false)
            ∉ ({(false, true), (false, false)} : Set (Bool × Bool)) by simp)]
        simp [testPBool, vOneFourth_coe]
        norm_num
      · have ht : t = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr (fun b => by cases b <;> assumption)
        rw [ht, Set.preimage_empty, setIntegral_empty, setIntegral_empty]
    · exact (((measurable_subtype_coe.comp Measurable.of_discrete).comp
        (comap_measurable _)).stronglyMeasurable).aestronglyMeasurable
  exact key.symm

/-- The comparators of the `Bool` instance are measurable. -/
theorem testCBool_meas {c : Bool → ℝ} (hc : c ∈ testCBool) : Measurable c := by
  unfold testCBool at hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl
  · exact measurable_const
  · exact Measurable.of_discrete

/-- Exact Bayes omniprediction on the feature-dependent `Bool` instance. -/
theorem test_bayes_bool :
    IsOmnipredictor testDBool testPBool {sqLoss} testCBool idK 0 := by
  apply bayes_isOmnipredictor
  · exact le_rfl
  · exact Measurable.of_discrete
  · intro ℓ _
    exact idK_meas ℓ
  · intro c hc
    exact testCBool_meas hc
  · intro ℓ hℓ y
    simp only [Set.mem_singleton_iff] at hℓ
    subst hℓ
    exact sqLoss_meas y
  · exact testDBool_bayes
  · exact idK_optimal
  · intro ℓ hℓ
    simp only [Set.mem_singleton_iff] at hℓ
    subst hℓ
    exact integrable_testDBool _
  · intro ℓ hℓ c hc
    simp only [Set.mem_singleton_iff] at hℓ
    subst hℓ
    exact integrable_testDBool _

/-- The Bayes action beats the feature-varying comparator on the `Bool` instance. -/
theorem test_bayes_bool_beats_flip :
    risk (fun a z => sqLoss (a z.1) z.2) testDBool (fun x => idK sqLoss (testPBool x))
      ≤ risk (fun a z => sqLoss (a z.1) z.2) testDBool flipC := by
  obtain ⟨_, hall⟩ := test_bayes_bool
  obtain ⟨_, _, hle⟩ := hall sqLoss (Set.mem_singleton sqLoss)
  have hmem : flipC ∈ testCBool := by
    unfold testCBool
    simp
  have h2 : (⨅ c : testCBool, (risk (fun a z => sqLoss (a z.1) z.2) testDBool (c : Bool → ℝ) : EReal))
      ≤ (risk (fun a z => sqLoss (a z.1) z.2) testDBool flipC : EReal) :=
    iInf_le _ (⟨_, hmem⟩ : testCBool)
  have h3 := add_le_add_left h2 ((0 : ℝ) : EReal)
  have h4 : (risk (fun a z => sqLoss (a z.1) z.2) testDBool (fun x => idK sqLoss (testPBool x)) : EReal)
      ≤ (risk (fun a z => sqLoss (a z.1) z.2) testDBool flipC : EReal) := by
    have h5 := hle.trans h3
    rwa [← EReal.coe_add, add_zero] at h5
  exact EReal.coe_le_coe_iff.mp h4

/-- Risk values on the `Bool` instance: Bayes `3 / 16` beats `1 / 4` and `1 / 2`. -/
theorem testBool_risk_values :
    risk (fun a z => sqLoss (a z.1) z.2) testDBool (fun x => idK sqLoss (testPBool x)) = 3 / 16 ∧
    risk (fun a z => sqLoss (a z.1) z.2) testDBool (fun _ => (0 : ℝ)) = 1 / 2 ∧
    risk (fun a z => sqLoss (a z.1) z.2) testDBool flipC = 1 / 4 := by
  have rstar : risk (fun a z => sqLoss (a z.1) z.2) testDBool (fun x => idK sqLoss (testPBool x))
      = 3 / 16 := by
    have hrisk : risk (fun a z => sqLoss (a z.1) z.2) testDBool (fun x => idK sqLoss (testPBool x))
        = ∫ z, sqLoss (idK sqLoss (testPBool z.1)) z.2 ∂testDBool := rfl
    rw [hrisk, integral_testDBool]
    simp [sqLoss, idK, testPBool, vThreeFourths_coe, vOneFourth_coe]
    norm_num
  have rc0 : risk (fun a z => sqLoss (a z.1) z.2) testDBool (fun _ => (0 : ℝ)) = 1 / 2 := by
    have hrisk : risk (fun a z => sqLoss (a z.1) z.2) testDBool (fun _ => (0 : ℝ))
        = ∫ z, sqLoss ((fun _ : Bool => (0 : ℝ)) z.1) z.2 ∂testDBool := rfl
    rw [hrisk, integral_testDBool]
    simp [sqLoss]
    norm_num
  have rc1 : risk (fun a z => sqLoss (a z.1) z.2) testDBool flipC = 1 / 4 := by
    have hrisk : risk (fun a z => sqLoss (a z.1) z.2) testDBool flipC
        = ∫ z, sqLoss (flipC z.1) z.2 ∂testDBool := rfl
    rw [hrisk, integral_testDBool]
    simp [sqLoss, flipC]
    norm_num
  exact ⟨rstar, rc0, rc1⟩

-- Even for no losses, the two errors must separately be nonnegative.
example (ε η : ℝ) : IsDecisionOmnipredictor testD testP ∅ testC zeroK ε η ↔
    0 ≤ ε ∧ 0 ≤ η := by
  simp only [IsDecisionOmnipredictor, IsOmnipredictor, Set.notMem_empty, false_implies,
    forall_const, and_true, true_and]
  exact ⟨fun ⟨he, hn, _⟩ => ⟨he, hn⟩, fun ⟨he, hn⟩ => ⟨he, hn, add_nonneg he hn⟩⟩

-- The comparator condition is vacuous for the empty class, not the action condition.
example : IsDecisionOmnipredictor testD testP {sqLoss} ∅ idK 0 0 :=
  ⟨le_rfl, le_rfl, idK_optimal, by simpa using test_bayes_empty⟩

-- Assigning the whole unit of error to the action is enough for the constant-zero rule.
example : IsDecisionOmnipredictor testD testP {sqLoss} testC zeroK 0 1 := by
  refine ⟨le_rfl, zero_le_one, ?_, by simpa using test_bayes_approx⟩
  intro ℓ hℓ v
  obtain rfl := Set.mem_singleton_iff.mp hℓ
  rw [sqLoss_iInf, ← EReal.coe_add, EReal.coe_le_coe_iff]
  change bernoulliLoss sqLoss v 0 ≤ _
  have hv := Set.mem_Icc.mp v.2
  simp only [sqLoss_mix, sqLoss_true, sqLoss_false]
  nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hv.2)]

-- The same total risk budget cannot buy exact decisions: even a forecast outside
-- the range of the predictor must be handled optimally.
example : IsOmnipredictor testD testP {sqLoss} testC zeroK 1 ∧
    ¬ IsDecisionOmnipredictor testD testP {sqLoss} testC zeroK 1 0 := by
  refine ⟨test_bayes_approx, fun h => ?_⟩
  have bad := ((isDecisionOmnipredictor_iff ..).mp h).2.2.1 sqLoss
    (Set.mem_singleton _) 1 1
  norm_num [zeroK, sqLoss_mix, sqLoss_true, sqLoss_false] at bad

-- The per-loss witness competes with the constant-zero comparator, whose risk is 1/3.
example : ∃ g : unitInterval → ℝ,
    risk (fun a z => sqLoss (a z.1) z.2) testD (fun x => g (testP x)) ≤ 1 / 3 := by
  have h : IsDecisionOmnipredictor testD testP {sqLoss} testC idK 0 0 :=
    ⟨le_rfl, le_rfl, idK_optimal, by simpa using test_bayes_exact⟩
  obtain ⟨g, _, hg⟩ := h.exists_postprocessing sqLoss (Set.mem_singleton _)
  have h0 := (hg (fun _ => 0) (by simp [testC])).2
  exact ⟨g, by simpa [test_risk_values.2.1] using h0⟩

end CSLibExtTest.ComputerScience.Omnipredictors

end
