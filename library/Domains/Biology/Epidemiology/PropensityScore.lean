/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Propensity scores and strong ignorability

`WantedExt.Biology.PropensityScoreWanted.treatmentProbability` and
`WantedExt.Biology.PropensityScoreWanted.treatmentMean` are conditional-law versions of
binary treatment probabilities and treatment-group response means.

## Main results

* `WantedExt.Biology.PropensityScoreWanted.propensity_score_balancing_strong_ignorability`
  assumes a standard Borel probability space, standard Borel covariate and score spaces,
  and measurable `X`, `Z`, `r₁`, and `r₀`. For a measurable version `e` of
  `P(Z = true | X = x)` almost everywhere for the law of `X`, it proves that both `e(X)`
  and `X` are balancing scores, and that a measurable `b` is balancing exactly when
  `e(X) = f(b(X))` almost everywhere for some measurable `f`. Under joint strong
  ignorability given `X`, overlap `0 < e x < 1` at every `x`, and integrability of `r₁`
  and `r₀`, every measurable balancing score `b` preserves joint conditional independence
  and overlap almost everywhere for the law of `b(X)`. The treatment-mean difference
  given `b(X)` is integrable for that law, identifies the conditional mean of `r₁ - r₀`
  almost everywhere, and averages to `E(r₁ - r₀)`. The proof uses conditional distributions,
  the tower property, and factorization of conditional joint laws.

Source: P. R. Rosenbaum and D. B. Rubin, "The Central Role of the Propensity Score in
Observational Studies for Causal Effects", Biometrika 70 (1983), 41–55,
https://doi.org/10.1093/biomet/70.1.41.
-/

@[expose] public section

namespace WantedExt.Biology.PropensityScoreWanted

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

/-- A version of `P(Z = z | S = s)` supplied by the regular conditional distribution.
Its values on null strata are determined by `condDistrib`. -/
noncomputable def treatmentProbability {Ω B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace B]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → Bool) (S : Ω → B) (z : Bool) : B → ℝ :=
  fun s => (condDistrib Z S μ s {z}).toReal

/-- A version of `E(r | S = s, Z = z)`, obtained by dividing the conditional
`r * 1_{Z = z}` moment by the conditional treatment probability. Real division gives
zero when the denominator is zero; the theorem uses this version only almost everywhere
under overlap. Nonintegrable conditional moments have the Bochner integral's zero default. -/
noncomputable def treatmentMean {Ω B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace B]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → Bool) (S : Ω → B)
    (r : Ω → ℝ) (z : Bool) : B → ℝ :=
  fun s => (∫ y : ℝ × Bool, if y.2 = z then y.1 else 0
    ∂condDistrib (fun ω => (r ω, Z ω)) S μ s) / treatmentProbability μ Z S z s

private lemma bool_measure_eq {μ ν : Measure Bool} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : μ.real {true} = ν.real {true}) : μ = ν := by
  have ht : μ {true} = ν {true} := (measureReal_eq_measureReal_iff).mp h
  have hc : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by
    ext z
    cases z <;> simp
  apply Measure.ext_of_singleton
  intro z
  cases z
  · rw [hc, prob_compl_eq_one_sub (measurableSet_singleton true),
      prob_compl_eq_one_sub (measurableSet_singleton true), ht]
  · exact ht
private lemma score_comap_le {Ω A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (X : Ω → A) (b : A → B) (hb : Measurable b) :
    MeasurableSpace.comap (b ∘ X) inferInstance ≤ MeasurableSpace.comap X inferInstance := by
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hb.comap_le
private lemma probability_same_sigma {Ω A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → Bool) (X : Ω → A) (S : Ω → B)
    (hZ : Measurable Z) (hX : Measurable X) (hS : Measurable S)
    (hσ : MeasurableSpace.comap X inferInstance = MeasurableSpace.comap S inferInstance) :
    (fun ω => (condDistrib Z X μ (X ω)).real {true}) =ᵐ[μ]
      fun ω => (condDistrib Z S μ (S ω)).real {true} := by
  have hx := condDistrib_ae_eq_condExp (μ := μ) hX hZ (measurableSet_singleton true)
  have hs := condDistrib_ae_eq_condExp (μ := μ) hS hZ (measurableSet_singleton true)
  rw [hσ] at hx
  exact hx.trans hs.symm
private lemma conditional_independence_iff_probability {Ω A B : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] [MeasurableSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → A) (Z : Ω → Bool) (S : Ω → B)
    (hX : Measurable X) (hZ : Measurable Z) (hS : Measurable S) :
    (X ⟂ᵢ[S, hS; μ] Z) ↔
      (fun ω => (condDistrib Z (fun ω => (S ω, X ω)) μ (S ω, X ω)).real {true}) =ᵐ[μ]
        fun ω => (condDistrib Z S μ (S ω)).real {true} := by
  have hpair : Measurable (fun ω => (S ω, X ω)) := hS.prodMk hX
  rw [condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hZ hX hS]
  constructor
  · intro h
    filter_upwards [ae_of_ae_map hpair.aemeasurable h] with ω hω
    rw [hω, Kernel.prodMkRight_apply]
  · intro h
    have heq : ∀ᵐ sx ∂μ.map (fun ω => (S ω, X ω)),
        (condDistrib Z (fun ω => (S ω, X ω)) μ sx).real {true} =
          (condDistrib Z S μ sx.1).real {true} :=
      (ae_map_iff hpair.aemeasurable (measurableSet_eq_fun
        (Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal
        ((Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal.comp
          measurable_fst))).2 h
    filter_upwards [heq] with sx hsx
    apply bool_measure_eq
    simpa only [Kernel.prodMkRight_apply] using hsx
private lemma balancing_iff_probability {Ω A B : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] [MeasurableSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → A) (Z : Ω → Bool) (b : A → B)
    (hX : Measurable X) (hZ : Measurable Z) (hb : Measurable b) :
    (X ⟂ᵢ[b ∘ X, hb.comp hX; μ] Z) ↔
      (fun ω => (condDistrib Z X μ (X ω)).real {true}) =ᵐ[μ]
        fun ω => (condDistrib Z (b ∘ X) μ ((b ∘ X) ω)).real {true} := by
  let S := b ∘ X
  have hS : Measurable S := hb.comp hX
  have hpair : Measurable (fun ω => (S ω, X ω)) := hS.prodMk hX
  have hσ : MeasurableSpace.comap (fun ω => (S ω, X ω)) inferInstance =
      MeasurableSpace.comap X inferInstance := by
    exact (MeasurableSpace.comap_prodMk S X).trans
      (sup_of_le_right (score_comap_le X b hb))
  have hp := probability_same_sigma μ Z (fun ω => (S ω, X ω)) X hZ hpair hX hσ
  rw [conditional_independence_iff_probability μ X Z S hX hZ hS]
  exact ⟨fun h => hp.symm.trans h, fun h => hp.trans h⟩
/-- Tower property: for `m₁ ≤ m₂ ≤ m0` and a finite measure `μ`, if `μ[f | m₂]` is a.e. equal
to an `m₁`-strongly measurable `g`, then `μ[f | m₁]` is a.e. equal to `g`. -/
private lemma condExp_ae_eq_of_tower {Ω : Type*} {m₁ m₂ m0 : MeasurableSpace Ω}
    {μ : Measure[m0] Ω} [IsFiniteMeasure μ] (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m0)
    {f g : Ω → ℝ} (hg : StronglyMeasurable[m₁] g) (h : μ[f | m₂] =ᵐ[μ] g) :
    μ[f | m₁] =ᵐ[μ] g := by
  rw [← condExp_of_stronglyMeasurable (hm₁₂.trans hm₂) hg (integrable_condExp.congr h)]
  exact (condExp_condExp_of_le hm₁₂ hm₂).symm.trans (condExp_congr_ae h)
private lemma probability_of_factorization {Ω A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → A) (Z : Ω → Bool) (S : Ω → B)
    (hX : Measurable X) (hZ : Measurable Z) (hS : Measurable S)
    (hle : MeasurableSpace.comap S inferInstance ≤ MeasurableSpace.comap X inferInstance)
    (f : B → ℝ) (hf : Measurable f)
    (heq : (fun ω => (condDistrib Z X μ (X ω)).real {true}) =ᵐ[μ] f ∘ S) :
    (fun ω => (condDistrib Z X μ (X ω)).real {true}) =ᵐ[μ]
      fun ω => (condDistrib Z S μ (S ω)).real {true} := by
  have hpX := condDistrib_ae_eq_condExp (μ := μ) hX hZ (measurableSet_singleton true)
  have hpS := condDistrib_ae_eq_condExp (μ := μ) hS hZ (measurableSet_singleton true)
  have hx := hpX.symm.trans heq
  have hfm : Measurable[MeasurableSpace.comap S inferInstance] (f ∘ S) :=
    hf.comp (Measurable.of_comap_le le_rfl)
  have hs := condExp_ae_eq_of_tower hle hX.comap_le hfm.stronglyMeasurable hx
  exact heq.trans (hpS.trans hs).symm
private lemma balancing_iff_factorization {Ω A B : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] [MeasurableSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → A) (Z : Ω → Bool) (e : A → ℝ)
    (hX : Measurable X) (hZ : Measurable Z)
    (hprop : e =ᵐ[μ.map X] fun x => (condDistrib Z X μ x).real {true})
    (b : A → B) (hb : Measurable b) :
    (X ⟂ᵢ[b ∘ X, hb.comp hX; μ] Z) ↔
      ∃ f : B → ℝ, Measurable f ∧ e ∘ X =ᵐ[μ] f ∘ (b ∘ X) := by
  have hp : e ∘ X =ᵐ[μ] fun ω => (condDistrib Z X μ (X ω)).real {true} :=
    ae_of_ae_map hX.aemeasurable hprop
  rw [balancing_iff_probability μ X Z b hX hZ hb]
  constructor
  · intro h
    refine ⟨fun s => (condDistrib Z (b ∘ X) μ s).real {true}, ?_, hp.trans h⟩
    exact (Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal
  · rintro ⟨f, hf, heq⟩
    exact probability_of_factorization μ X Z (b ∘ X) hX hZ (hb.comp hX)
      (score_comap_le X b hb) f hf (hp.symm.trans heq)
private lemma independence_of_balancing {Ω A B C : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] [MeasurableSpace B]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → A) (Z : Ω → Bool)
    (R : Ω → C) (b : A → B) (hX : Measurable X) (hZ : Measurable Z)
    (hR : Measurable R) (hb : Measurable b)
    (hRX : R ⟂ᵢ[X, hX; μ] Z) (hbal : X ⟂ᵢ[b ∘ X, hb.comp hX; μ] Z) :
    R ⟂ᵢ[b ∘ X, hb.comp hX; μ] Z := by
  let S := b ∘ X
  have hS : Measurable S := hb.comp hX
  have hXR : Measurable (fun ω => (X ω, R ω)) := hX.prodMk hR
  have hSR : Measurable (fun ω => (S ω, R ω)) := hS.prodMk hR
  have hbalp := (balancing_iff_probability μ X Z b hX hZ hb).1 hbal
  have hRp := (conditional_independence_iff_probability μ R Z X hR hZ hX).1 hRX
  have hpXR := condDistrib_ae_eq_condExp (μ := μ) hXR hZ (measurableSet_singleton true)
  have hpSR := condDistrib_ae_eq_condExp (μ := μ) hSR hZ (measurableSet_singleton true)
  have hbase := hpXR.symm.trans (hRp.trans hbalp)
  have hle : MeasurableSpace.comap (fun ω => (S ω, R ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω => (X ω, R ω)) inferInstance := by
    change MeasurableSpace.comap (fun ω => (S ω, R ω))
      ((inferInstance : MeasurableSpace B).prod (inferInstance : MeasurableSpace C)) ≤
        MeasurableSpace.comap (fun ω => (X ω, R ω))
          ((inferInstance : MeasurableSpace A).prod (inferInstance : MeasurableSpace C))
    rw [MeasurableSpace.comap_prodMk, MeasurableSpace.comap_prodMk]
    exact sup_le_sup (score_comap_le X b hb) le_rfl
  have hSm : Measurable[MeasurableSpace.comap (fun ω => (S ω, R ω)) inferInstance] S :=
    measurable_fst.comp (Measurable.of_comap_le le_rfl)
  have hpm : StronglyMeasurable[MeasurableSpace.comap (fun ω => (S ω, R ω)) inferInstance]
      (fun ω => (condDistrib Z S μ (S ω)).real {true}) :=
    ((Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal.comp
      hSm).stronglyMeasurable
  have hp := hpSR.trans (condExp_ae_eq_of_tower hle hXR.comap_le hpm hbase)
  exact (conditional_independence_iff_probability μ R Z S hR hZ hS).2 hp
private lemma treatment_mean_eq {Ω B : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → Bool) (S : Ω → B)
    (r : Ω → ℝ) (hZ : Measurable Z) (hS : Measurable S) (hr : Measurable r)
    (hind : r ⟂ᵢ[S, hS; μ] Z) (z : Bool)
    (hpos : ∀ᵐ s ∂μ.map S, treatmentProbability μ Z S z s ≠ 0) :
    treatmentMean μ Z S r z =ᵐ[μ.map S] fun s => ∫ y : ℝ, y ∂condDistrib r S μ s := by
  have hfactor := (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hr hZ hS).1 hind
  rw [← Measure.compProd_eq_comp_prod] at hfactor
  have hjoint := condDistrib_ae_eq_of_measure_eq_compProd hS.aemeasurable
    (hr.prodMk hZ).aemeasurable hfactor
  have hif : (fun y : ℝ × Bool => if y.2 = z then y.1 else 0) =
      fun y => y.1 * ({z} : Set Bool).indicator (fun _ => (1 : ℝ)) y.2 := by
    ext y
    by_cases h : y.2 = z <;> simp [Set.indicator, h]
  filter_upwards [hjoint, hpos] with s hs hps
  unfold treatmentMean
  rw [hs, Kernel.prod_apply, hif,
    integral_prod_mul (fun y : ℝ => y) (({z} : Set Bool).indicator (fun _ => (1 : ℝ))),
    integral_indicator_const 1 (measurableSet_singleton z)]
  simp only [smul_eq_mul, mul_one]
  exact mul_div_cancel_right₀ _ hps
private lemma conditional_means_sub {Ω B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace B] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → B) (r₁ r₀ : Ω → ℝ) (hS : Measurable S)
    (hr₁ : Measurable r₁) (hr₀ : Measurable r₀)
    (hi₁ : Integrable r₁ μ) (hi₀ : Integrable r₀ μ) :
    Integrable
      (fun s => (∫ y : ℝ, y ∂condDistrib r₁ S μ s) - ∫ y : ℝ, y ∂condDistrib r₀ S μ s)
      (μ.map S) ∧
    ((fun s => (∫ y : ℝ, y ∂condDistrib r₁ S μ s) - ∫ y : ℝ, y ∂condDistrib r₀ S μ s)
      =ᵐ[μ.map S] fun s => ∫ y : ℝ, y ∂condDistrib (fun ω => r₁ ω - r₀ ω) S μ s) ∧
    (∫ s, (∫ y : ℝ, y ∂condDistrib r₁ S μ s) - ∫ y : ℝ, y ∂condDistrib r₀ S μ s
      ∂μ.map S) = ∫ ω, r₁ ω - r₀ ω ∂μ := by
  let m₁ : B → ℝ := fun s => ∫ y : ℝ, y ∂condDistrib r₁ S μ s
  let m₀ : B → ℝ := fun s => ∫ y : ℝ, y ∂condDistrib r₀ S μ s
  let md : B → ℝ := fun s => ∫ y : ℝ, y ∂condDistrib (fun ω => r₁ ω - r₀ ω) S μ s
  have hm₁ : StronglyMeasurable m₁ :=
    (measurable_snd.stronglyMeasurable :
      StronglyMeasurable (Prod.snd : B × ℝ → ℝ)).integral_condDistrib
  have hm₀ : StronglyMeasurable m₀ :=
    (measurable_snd.stronglyMeasurable :
      StronglyMeasurable (Prod.snd : B × ℝ → ℝ)).integral_condDistrib
  have hmd : StronglyMeasurable md :=
    (measurable_snd.stronglyMeasurable :
      StronglyMeasurable (Prod.snd : B × ℝ → ℝ)).integral_condDistrib
  have hi₁map : Integrable (Prod.snd : B × ℝ → ℝ) (μ.map (fun ω => (S ω, r₁ ω))) :=
    (integrable_map_measure measurable_snd.stronglyMeasurable.aestronglyMeasurable
      (hS.prodMk hr₁).aemeasurable).2 hi₁
  have hi₀map : Integrable (Prod.snd : B × ℝ → ℝ) (μ.map (fun ω => (S ω, r₀ ω))) :=
    (integrable_map_measure measurable_snd.stronglyMeasurable.aestronglyMeasurable
      (hS.prodMk hr₀).aemeasurable).2 hi₀
  have him₁ : Integrable m₁ (μ.map S) :=
    hi₁map.integral_condDistrib_map hS.aemeasurable hr₁.aemeasurable
  have him₀ : Integrable m₀ (μ.map S) :=
    hi₀map.integral_condDistrib_map hS.aemeasurable hr₀.aemeasurable
  have hc₁ := condExp_ae_eq_integral_condDistrib' hS hi₁
  have hc₀ := condExp_ae_eq_integral_condDistrib' hS hi₀
  have hcd := condExp_ae_eq_integral_condDistrib' hS (hi₁.sub hi₀)
  have hsub := condExp_sub hi₁ hi₀ (m := MeasurableSpace.comap S inferInstance)
  have hx : (fun ω => m₁ (S ω) - m₀ (S ω)) =ᵐ[μ] fun ω => md (S ω) :=
    (hc₁.sub hc₀).symm.trans (hsub.symm.trans hcd)
  have heq : (fun s => m₁ s - m₀ s) =ᵐ[μ.map S] md :=
    (ae_map_iff hS.aemeasurable (measurableSet_eq_fun (hm₁.sub hm₀).measurable hmd.measurable)).2 hx
  refine ⟨him₁.sub him₀, heq, ?_⟩
  calc
    (∫ s, m₁ s - m₀ s ∂μ.map S) = ∫ ω, m₁ (S ω) - m₀ (S ω) ∂μ :=
      integral_map hS.aemeasurable (hm₁.sub hm₀).aestronglyMeasurable
    _ = ∫ ω, μ[r₁ | MeasurableSpace.comap S inferInstance] ω -
        μ[r₀ | MeasurableSpace.comap S inferInstance] ω ∂μ :=
      integral_congr_ae (hc₁.sub hc₀).symm
    _ = ∫ ω, r₁ ω - r₀ ω ∂μ := by
      rw [integral_sub integrable_condExp integrable_condExp,
        integral_condExp hS.comap_le, integral_condExp hS.comap_le, integral_sub hi₁ hi₀]

/-- The propensity score balances treatment, characterizes measurable balancing scores,
preserves strong ignorability, and identifies the average treatment effect.

The sample space, covariate space and score space are standard Borel spaces, `μ` is a
probability measure, and all random variables and scores are measurable. Treatment
`true` represents `1`, and `false` represents `0`. The measurable function `e` is a
version of `P(Z = true | X = x)`. Version identities and factorization are almost-everywhere
statements; overlap for this version is assumed at every covariate value. Strong
ignorability uses conditional independence of the joint pair `(r₁, r₀)`, not merely
independence of each response separately. Both real potential responses are integrable.

For every measurable `b`, balancing means Mathlib's `CondIndepFun` for `X` and `Z`
given `b ∘ X`. It holds precisely when `e(X) = f(b(X))` almost everywhere for a
measurable real function `f`. Under strong ignorability given `X`, for every
measurable balancing score `b`, the joint pair is conditionally independent of `Z`
given `b(X)`, and both treatment probabilities are strictly positive almost
everywhere for the law of `b(X)`. The difference of the
`treatmentMean` versions is integrable for that law, equals the conditional mean of
`r₁ - r₀` almost everywhere, and its integral is `E(r₁ - r₀)`. Null-stratum values do
not enter these conclusions. No finite or discrete covariate restriction is imposed.

Source: P. R. Rosenbaum and D. B. Rubin, "The Central Role of the Propensity Score in
Observational Studies for Causal Effects", Biometrika 70 (1983), 41–55,
https://doi.org/10.1093/biomet/70.1.41. -/
public theorem propensity_score_balancing_strong_ignorability
    {Ω A B : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace B] [StandardBorelSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → A) (Z : Ω → Bool) (r₁ r₀ : Ω → ℝ) (e : A → ℝ)
    (hX : Measurable X) (hZ : Measurable Z)
    (hr₁ : Measurable r₁) (hr₀ : Measurable r₀)
    (hi₁ : Integrable r₁ μ) (hi₀ : Integrable r₀ μ)
    (he : Measurable e)
    (hpropensity : e =ᵐ[Measure.map X μ] treatmentProbability μ Z X true) :
    (X ⟂ᵢ[e ∘ X, he.comp hX; μ] Z) ∧
    (X ⟂ᵢ[X, hX; μ] Z) ∧
    (∀ (b : A → B) (hb : Measurable b),
      (X ⟂ᵢ[b ∘ X, hb.comp hX; μ] Z) ↔
        ∃ f : B → ℝ, Measurable f ∧ e ∘ X =ᵐ[μ] f ∘ (b ∘ X)) ∧
    (((fun ω => (r₁ ω, r₀ ω)) ⟂ᵢ[X, hX; μ] Z) →
      (∀ x, 0 < e x ∧ e x < 1) →
      ∀ (b : A → B) (hb : Measurable b),
        (X ⟂ᵢ[b ∘ X, hb.comp hX; μ] Z) →
        ((fun ω => (r₁ ω, r₀ ω)) ⟂ᵢ[b ∘ X, hb.comp hX; μ] Z) ∧
        (∀ᵐ s ∂Measure.map (b ∘ X) μ,
          0 < treatmentProbability μ Z (b ∘ X) true s ∧
          treatmentProbability μ Z (b ∘ X) true s < 1) ∧
        Integrable
          (fun s => treatmentMean μ Z (b ∘ X) r₁ true s -
            treatmentMean μ Z (b ∘ X) r₀ false s)
          (Measure.map (b ∘ X) μ) ∧
        ((fun s => treatmentMean μ Z (b ∘ X) r₁ true s -
          treatmentMean μ Z (b ∘ X) r₀ false s) =ᵐ[Measure.map (b ∘ X) μ]
          fun s => ∫ y : ℝ, y ∂condDistrib (fun ω => r₁ ω - r₀ ω) (b ∘ X) μ s) ∧
        (∫ s, treatmentMean μ Z (b ∘ X) r₁ true s -
          treatmentMean μ Z (b ∘ X) r₀ false s ∂Measure.map (b ∘ X) μ) =
          ∫ ω, r₁ ω - r₀ ω ∂μ)
    := by
  have : Nonempty A := (nonempty_of_isProbabilityMeasure μ).map X
  have hprop : e =ᵐ[μ.map X] fun x => (condDistrib Z X μ x).real {true} := hpropensity
  have hfirst : X ⟂ᵢ[e ∘ X, he.comp hX; μ] Z :=
    (balancing_iff_factorization μ X Z e hX hZ hprop e he).2
      ⟨id, measurable_id, Filter.EventuallyEq.rfl⟩
  refine ⟨hfirst, condIndepFun_self_left hZ hX,
    fun b hb => balancing_iff_factorization μ X Z e hX hZ hprop b hb, ?_⟩
  intro hignorability hoverlap b hb hbal
  let S := b ∘ X
  have hS : Measurable S := hb.comp hX
  have hind : (fun ω => (r₁ ω, r₀ ω)) ⟂ᵢ[S, hS; μ] Z :=
    independence_of_balancing μ X Z (fun ω => (r₁ ω, r₀ ω)) b
      hX hZ (hr₁.prodMk hr₀) hb hignorability hbal
  have hpX : e ∘ X =ᵐ[μ] fun ω => treatmentProbability μ Z X true (X ω) :=
    ae_of_ae_map hX.aemeasurable hpropensity
  have hp : e ∘ X =ᵐ[μ] fun ω => treatmentProbability μ Z S true (S ω) :=
    hpX.trans ((balancing_iff_probability μ X Z b hX hZ hb).1 hbal)
  have hpm : Measurable (treatmentProbability μ Z S true) :=
    (Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal
  have hov : ∀ᵐ s ∂μ.map S,
      0 < treatmentProbability μ Z S true s ∧ treatmentProbability μ Z S true s < 1 := by
    refine (ae_map_iff hS.aemeasurable
      ((measurableSet_lt measurable_const hpm).inter
        (measurableSet_lt hpm measurable_const))).2 ?_
    filter_upwards [hp] with ω hω
    rw [← hω]
    exact hoverlap (X ω)
  have htrue : ∀ᵐ s ∂μ.map S, treatmentProbability μ Z S true s ≠ 0 :=
    hov.mono fun _ hs => ne_of_gt hs.1
  have hc : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by
    ext z
    cases z <;> simp
  have hfalse : ∀ᵐ s ∂μ.map S, treatmentProbability μ Z S false s ≠ 0 := by
    filter_upwards [hov] with s hs
    have hcomp : treatmentProbability μ Z S false s =
        1 - treatmentProbability μ Z S true s := by
      change (condDistrib Z S μ s).real {false} = 1 - (condDistrib Z S μ s).real {true}
      rw [hc, probReal_compl_eq_one_sub (measurableSet_singleton true)]
    rw [hcomp]
    exact ne_of_gt (sub_pos.mpr hs.2)
  have hmean₁ := treatment_mean_eq μ Z S r₁ hZ hS hr₁
    (hind.comp measurable_fst measurable_id) true htrue
  have hmean₀ := treatment_mean_eq μ Z S r₀ hZ hS hr₀
    (hind.comp measurable_snd measurable_id) false hfalse
  have hmeans := hmean₁.sub hmean₀
  have hsub := conditional_means_sub μ S r₁ r₀ hS hr₁ hr₀ hi₁ hi₀
  exact ⟨hind, hov, hsub.1.congr hmeans.symm, hmeans.trans hsub.2.1,
    (integral_congr_ae hmeans).trans hsub.2.2⟩

end WantedExt.Biology.PropensityScoreWanted
