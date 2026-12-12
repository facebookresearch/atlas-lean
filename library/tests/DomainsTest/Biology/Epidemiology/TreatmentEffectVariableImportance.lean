/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TreatmentEffectVariableImportance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum

/-!
# Tests for treatment-effect variable importance measures

Two consequences of `treatmentEffectVariableImportance` in its general setting: the AIPW
pseudo-outcome has the average treatment effect as its mean, and the unscaled importance
`Θ_s` never exceeds `Var[τ(X)]`, the importance of all covariates. A concrete instance on two
outcomes with a fair-coin treatment, no covariates and a constant individual effect checks that
the hypotheses can all hold: the CATE is identified as the constant effect `1`, its variance is
`0`, so the scaled share is undefined while `Θ_s = 0`. A second instance, with two independent
fair coins for the treatment and a binary covariate `X` and potential outcomes `2 X` and `0`,
has a heterogeneous effect: the CATE `2 X` has variance `1`, `Θ_univ = 1`, and the scaled share
is defined and lies in `[0, 1]`.

Source: O. Hines, K. Diaz-Ordaz and S. Vansteelandt, "Variable importance measures for
heterogeneous causal effects", Biometrics 81(4) (2025), ujaf140, Sections 1 and 2,
https://doi.org/10.1093/biomtc/ujaf140.
-/

namespace DomainsTest.Biology.Epidemiology.TreatmentEffectVariableImportance

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Causality (aipwScore observed)
open WantedExt.Biology.TreatmentEffectVariableImportanceWanted

section General

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {p : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Fin p → ℝ} {A Y Y₁ Y₀ : Ω → ℝ}
  {pscore : (Fin p → ℝ) → ℝ} {oreg : ℝ → (Fin p → ℝ) → ℝ}

/-- Under the hypotheses of `treatmentEffectVariableImportance`, the mean of the AIPW
pseudo-outcome is the average treatment effect `E[Y₁ - Y₀]`. -/
theorem integral_aipwScore_eq_ate (s : Finset (Fin p))
    (hX : Measurable X) (hA : Measurable A) (hY : Measurable Y)
    (hY₁ : Measurable Y₁) (hY₀ : Measurable Y₀)
    (hAbin : ∀ᵐ ω ∂μ, A ω = 0 ∨ A ω = 1)
    (hcons : Y =ᵐ[μ] observed {ω | A ω = 1} Y₀ Y₁)
    (hexch₁ : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y₁ A μ)
    (hexch₀ : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y₀ A μ)
    (hY₁₂ : MemLp Y₁ 2 μ) (hY₀₂ : MemLp Y₀ 2 μ) (hpscore : Measurable pscore)
    (hπdef : (fun ω => pscore (X ω)) =ᵐ[μ] μ[A | MeasurableSpace.comap X inferInstance])
    (hpos : ∀ᵐ ω ∂μ, 0 < pscore (X ω) ∧ pscore (X ω) < 1)
    (horeg : ∀ a, Measurable (oreg a))
    (hμdef : (fun ω => oreg (A ω) (X ω)) =ᵐ[μ]
      μ[Y | MeasurableSpace.comap (fun ω => (A ω, X ω)) inferInstance]) :
    ∫ ω, aipwScore {ω | A ω = 1} X Y pscore (oreg 0) (oreg 1) ω ∂μ =
      ∫ ω, (Y₁ ω - Y₀ ω) ∂μ := by
  have h := (treatmentEffectVariableImportance μ X A Y Y₁ Y₀ pscore oreg s hX hA hY hY₁ hY₀
    hAbin hcons hexch₁ hexch₀ hY₁₂ hY₀₂ hpscore hπdef hpos horeg hμdef).2.2.2.2.2.2.2.2.2.2.1
  rw [← integral_condExp hX.comap_le, integral_congr_ae h, cateRV,
    integral_condExp hX.comap_le]
  rfl

/-- Under the hypotheses of `treatmentEffectVariableImportance`, the importance `Θ_s` of
any covariate set is at most `Var[τ(X)]`, which is `Θ_univ`. -/
theorem teVIM_le_teVIM_univ (s : Finset (Fin p))
    (hX : Measurable X) (hA : Measurable A) (hY : Measurable Y)
    (hY₁ : Measurable Y₁) (hY₀ : Measurable Y₀)
    (hAbin : ∀ᵐ ω ∂μ, A ω = 0 ∨ A ω = 1)
    (hcons : Y =ᵐ[μ] observed {ω | A ω = 1} Y₀ Y₁)
    (hexch₁ : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y₁ A μ)
    (hexch₀ : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y₀ A μ)
    (hY₁₂ : MemLp Y₁ 2 μ) (hY₀₂ : MemLp Y₀ 2 μ) (hpscore : Measurable pscore)
    (hπdef : (fun ω => pscore (X ω)) =ᵐ[μ] μ[A | MeasurableSpace.comap X inferInstance])
    (hpos : ∀ᵐ ω ∂μ, 0 < pscore (X ω) ∧ pscore (X ω) < 1)
    (horeg : ∀ a, Measurable (oreg a))
    (hμdef : (fun ω => oreg (A ω) (X ω)) =ᵐ[μ]
      μ[Y | MeasurableSpace.comap (fun ω => (A ω, X ω)) inferInstance]) :
    teVIM μ Y₁ Y₀ X s ≤ teVIM μ Y₁ Y₀ X Finset.univ := by
  have h := treatmentEffectVariableImportance μ X A Y Y₁ Y₀ pscore oreg s hX hA hY hY₁ hY₀
    hAbin hcons hexch₁ hexch₀ hY₁₂ hY₀₂ hpscore hπdef hpos horeg hμdef
  rw [h.2.2.2.2.1, h.2.2.2.2.2.2.2.1]
  linarith [variance_nonneg (cateSubRV μ Y₁ Y₀ X s) μ]

end General

section Instance

/-- A fair coin. -/
noncomputable abbrev coin : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- No covariates. -/
abbrev noCov : Bool → Fin 0 → ℝ := fun _ => 0

/-- Treatment `1` on `true` and `0` on `false`. -/
noncomputable abbrev treat : Bool → ℝ := fun ω => if ω then 1 else 0

/-- The observed outcome: `2` when treated and `1` otherwise. -/
noncomputable abbrev outcome : Bool → ℝ := fun ω => if ω then 2 else 1

/-- The outcome regression: `2` at treatment `1` and `1` otherwise. -/
noncomputable abbrev reg : ℝ → (Fin 0 → ℝ) → ℝ := fun a _ => if a = 1 then 2 else 1

private lemma integral_treat : ∫ ω, treat ω ∂coin = 1 / 2 := by
  rw [integral_bernoulliMeasure]
  norm_num [treat]

/-- With a fair-coin treatment, potential outcomes `2` and `1` and no covariates, every
hypothesis of `treatmentEffectVariableImportance` holds; the CATE is the constant effect `1`,
its variance is `0`, and so the scaled share is `none` while `Θ_s = 0`. -/
theorem constant_effect (s : Finset (Fin 0)) :
    (cateRV coin (fun _ => 2) (fun _ => 1) noCov =ᵐ[coin] fun _ => 1) ∧
    teVIMscaled coin (fun _ => 2) (fun _ => 1) noCov s = none ∧
    teVIM coin (fun _ => 2) (fun _ => 1) noCov s = 0 := by
  have hX : Measurable noCov := measurable_const
  have hA : Measurable treat := measurable_of_countable _
  have hπdef : (fun ω => (fun _ : Fin 0 → ℝ => (1 / 2 : ℝ)) (noCov ω)) =ᵐ[coin]
      coin[treat | MeasurableSpace.comap noCov inferInstance] := by
    rw [show MeasurableSpace.comap noCov inferInstance = ⊥ from MeasurableSpace.comap_const _,
      condExp_bot, integral_treat]
  have hgm : Measurable fun a : ℝ => if a = 1 then (2 : ℝ) else 1 :=
    Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
  have hYm : StronglyMeasurable[MeasurableSpace.comap (fun ω => (treat ω, noCov ω))
      inferInstance] outcome := by
    have h : Measurable[MeasurableSpace.comap (fun ω => (treat ω, noCov ω)) inferInstance]
        ((fun a : ℝ => if a = 1 then (2 : ℝ) else 1) ∘ Prod.fst ∘
          fun ω => (treat ω, noCov ω)) :=
      hgm.comp (measurable_fst.comp (comap_measurable _))
    have he : ((fun a : ℝ => if a = 1 then (2 : ℝ) else 1) ∘ Prod.fst ∘
        fun ω => (treat ω, noCov ω)) = outcome := by
      funext ω; cases ω <;> simp [outcome, treat]
    rw [he] at h
    exact h.stronglyMeasurable
  have hμdef : (fun ω => reg (treat ω) (noCov ω)) =ᵐ[coin]
      coin[outcome | MeasurableSpace.comap (fun ω => (treat ω, noCov ω)) inferInstance] := by
    rw [condExp_of_stronglyMeasurable (hA.prodMk hX).comap_le hYm Integrable.of_finite]
    exact Filter.Eventually.of_forall fun ω => by cases ω <;> simp [reg, treat, outcome]
  have h := treatmentEffectVariableImportance coin noCov treat outcome (fun _ => 2) (fun _ => 1)
    (fun _ => 1 / 2) reg s hX hA (measurable_of_countable _) measurable_const measurable_const
    (Filter.Eventually.of_forall fun ω => by cases ω <;> simp [treat])
    (Filter.Eventually.of_forall fun ω => by cases ω <;> simp [observed, outcome, treat])
    (condIndepFun_const_left 2 treat) (condIndepFun_const_left 1 treat)
    (memLp_const 2) (memLp_const 1) measurable_const hπdef
    (Filter.Eventually.of_forall fun _ => by norm_num)
    (fun _ => measurable_const) hμdef
  have hcate : cateRV coin (fun _ => 2) (fun _ => 1) noCov =ᵐ[coin] fun _ => 1 :=
    h.1.mono fun ω hω => by rw [hω]; norm_num [reg]
  have hvar : Var[cateRV coin (fun _ => 2) (fun _ => 1) noCov; coin] = 0 := by
    rw [variance_congr hcate, variance_eq_integral aemeasurable_const]
    simp
  exact ⟨hcate, h.2.2.2.2.2.2.2.2.2.1 hvar⟩

end Instance

section Heterogeneous

/-- Two independent fair coins: the first assigns the treatment, the second is the covariate. -/
noncomputable abbrev twoCoins : Measure (Bool × Bool) := coin.prod coin

/-- The value of a coin: `1` for `true` and `0` for `false`. -/
noncomputable abbrev side : Bool → ℝ := fun b => if b then 1 else 0

/-- The covariate: the second coin, as a vector of `ℝ ^ 1`. -/
noncomputable abbrev cov : Bool × Bool → Fin 1 → ℝ := fun ω _ => side ω.2

/-- The treatment: the first coin. -/
noncomputable abbrev treat₂ : Bool × Bool → ℝ := fun ω => side ω.1

/-- The treated potential outcome `2 X`; the control potential outcome is `0`. -/
noncomputable abbrev pot₁ : Bool × Bool → ℝ := fun ω => 2 * side ω.2

/-- The observed outcome: `2 X` when treated and `0` otherwise. -/
noncomputable abbrev obs : Bool × Bool → ℝ := fun ω => side ω.1 * (2 * side ω.2)

/-- The outcome regression: `2 x` at treatment `1` and `0` otherwise. -/
noncomputable abbrev reg₂ : ℝ → (Fin 1 → ℝ) → ℝ := fun a x => if a = 1 then 2 * x 0 else 0

/-- A function measurable for the σ-algebra of `X` is conditionally independent given `X` of any
measurable function. -/
private lemma condIndepFun_of_measurable_comap {Ω β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [MeasurableSpace β] {X : Ω → β}
    (hX : Measurable X) {f g : Ω → ℝ}
    (hf : Measurable[MeasurableSpace.comap X inferInstance] f) (hg : Measurable g) :
    CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le f g μ := by
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul (hf.mono hX.comap_le le_rfl) hg]
  intro s t hs ht
  have hfs : MeasurableSet[MeasurableSpace.comap X inferInstance] (f ⁻¹' s) := hf hs
  have hind : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      ((f ⁻¹' s).indicator fun _ => (1 : ℝ)) := stronglyMeasurable_const.indicator hfs
  have hgi : Integrable ((g ⁻¹' t).indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const 1).indicator (hg ht)
  have hfi : Integrable ((f ⁻¹' s).indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const 1).indicator (hX.comap_le _ hfs)
  have hmul : (f ⁻¹' s ∩ g ⁻¹' t).indicator (fun _ => (1 : ℝ)) =
      ((f ⁻¹' s).indicator fun _ => (1 : ℝ)) * (g ⁻¹' t).indicator fun _ => (1 : ℝ) := by
    funext ω
    by_cases h1 : ω ∈ f ⁻¹' s <;> by_cases h2 : ω ∈ g ⁻¹' t <;> simp [Set.indicator, h1, h2]
  have hprodi : Integrable (((f ⁻¹' s).indicator fun _ => (1 : ℝ)) *
      (g ⁻¹' t).indicator fun _ => (1 : ℝ)) μ :=
    hmul ▸ (integrable_const (1 : ℝ)).indicator ((hX.comap_le _ hfs).inter (hg ht))
  rw [hmul]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hind hprodi hgi] with ω h
  rw [h, Pi.mul_apply, condExp_of_stronglyMeasurable hX.comap_le hind hfi]

/-- With two independent fair coins, the first assigning the treatment and the second the binary
covariate `X`, potential outcomes `2 X` and `0`, every hypothesis of
`treatmentEffectVariableImportance` holds; the CATE `2 X` has variance `1`, so `Θ_univ = 1` and
the scaled share of the empty set is defined and lies in `[0, 1]`. -/
theorem heterogeneous_effect :
    Var[cateRV twoCoins pot₁ (fun _ => 0) cov; twoCoins] = 1 ∧
    teVIM twoCoins pot₁ (fun _ => 0) cov Finset.univ = 1 ∧
    ∃ v : ℝ, teVIMscaled twoCoins pot₁ (fun _ => 0) cov ∅ = some v ∧ 0 ≤ v ∧ v ≤ 1 := by
  have hX : Measurable cov := measurable_of_countable _
  have hA : Measurable treat₂ := measurable_of_countable _
  have hh2 : Measurable fun x : Fin 1 → ℝ => 2 * x 0 := by fun_prop
  have hpot : Measurable[MeasurableSpace.comap cov inferInstance] pot₁ :=
    hh2.comp (comap_measurable cov)
  have hindep : Indep (MeasurableSpace.comap treat₂ inferInstance)
      (MeasurableSpace.comap cov inferInstance) twoCoins :=
    (IndepFun_iff_Indep _ _ _).1 (indepFun_prod (μ := coin) (ν := coin)
      (measurable_of_countable side)
      (measurable_of_countable fun b : Bool => fun _ : Fin 1 => side b))
  have hπdef : (fun ω => (fun _ : Fin 1 → ℝ => (1 / 2 : ℝ)) (cov ω)) =ᵐ[twoCoins]
      twoCoins[treat₂ | MeasurableSpace.comap cov inferInstance] := by
    refine Filter.EventuallyEq.trans ?_ (condExp_indep_eq hA.comap_le hX.comap_le
      (comap_measurable treat₂).stronglyMeasurable hindep).symm
    refine Filter.Eventually.of_forall fun ω => ?_
    show (1 / 2 : ℝ) = ∫ ω, side ω.1 ∂twoCoins
    rw [integral_fun_fst, integral_bernoulliMeasure]
    norm_num
  have hh : Measurable fun p : ℝ × (Fin 1 → ℝ) => p.1 * (2 * p.2 0) := by fun_prop
  have hobs : Measurable[MeasurableSpace.comap (fun ω => (treat₂ ω, cov ω)) inferInstance] obs :=
    hh.comp (comap_measurable fun ω => (treat₂ ω, cov ω))
  have hμdef : (fun ω => reg₂ (treat₂ ω) (cov ω)) =ᵐ[twoCoins]
      twoCoins[obs | MeasurableSpace.comap (fun ω => (treat₂ ω, cov ω)) inferInstance] := by
    rw [condExp_of_stronglyMeasurable (hA.prodMk hX).comap_le hobs.stronglyMeasurable
      Integrable.of_finite]
    exact Filter.Eventually.of_forall fun ω => by
      rcases ω with ⟨a, b⟩; cases a <;> cases b <;> norm_num [reg₂, treat₂, cov, obs, side]
  have h := treatmentEffectVariableImportance twoCoins cov treat₂ obs pot₁ (fun _ => 0)
    (fun _ => 1 / 2) reg₂ ∅ hX hA (measurable_of_countable _) (hpot.mono hX.comap_le le_rfl)
    measurable_const
    (Filter.Eventually.of_forall fun ω => by rcases ω with ⟨a, b⟩; cases a <;> simp [treat₂, side])
    (Filter.Eventually.of_forall fun ω => by
      rcases ω with ⟨a, b⟩; cases a <;> simp [observed, obs, pot₁, treat₂, side])
    (condIndepFun_of_measurable_comap hX hpot hA) (condIndepFun_const_left 0 treat₂)
    (MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun ω => by
        rcases ω with ⟨a, b⟩; cases b <;> norm_num [pot₁, side]))
    (memLp_const 0) measurable_const hπdef
    (Filter.Eventually.of_forall fun _ => by norm_num)
    (fun _ => Measurable.ite (MeasurableSet.const _) hh2 measurable_const) hμdef
  have hcate : cateRV twoCoins pot₁ (fun _ => 0) cov =ᵐ[twoCoins] fun ω => 2 * side ω.2 :=
    h.1.mono fun ω hω => by rw [hω]; norm_num [reg₂, cov]
  have hvar : Var[cateRV twoCoins pot₁ (fun _ => 0) cov; twoCoins] = 1 := by
    rw [variance_congr hcate, variance_eq_integral (measurable_of_countable _).aemeasurable]
    have hint : ∫ ω, 2 * side ω.2 ∂twoCoins = 1 := by
      rw [integral_fun_snd (f := fun b => 2 * side b), integral_bernoulliMeasure]
      norm_num
    have hsq : ∀ ω : Bool × Bool, (2 * side ω.2 - 1) ^ 2 = 1 := by
      rintro ⟨a, b⟩; cases b <;> norm_num [side]
    simp only [hint, hsq, integral_const, smul_eq_mul, mul_one, probReal_univ]
  refine ⟨hvar, ?_, ?_⟩
  · rw [h.2.2.2.2.2.2.2.1, hvar]
  · exact h.2.2.2.2.2.2.2.2.1 (by rw [hvar]; norm_num)

end Heterogeneous

end DomainsTest.Biology.Epidemiology.TreatmentEffectVariableImportance
