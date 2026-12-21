/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.RieszRepresenter

/-!
# Tests for minimal representers and doubly robust moments

A constant nuisance subspace over two equally likely covariate values has functional
`γ ↦ 2 * E[γ]`, regression `3`, and target `6`. The outcome space is the product
of two copies of the uniform covariate law, with covariate map `Prod.fst`. The outcome
is `2` or `4` according to the covariate plus independent noise `-1` or `1`, so it
is not a function of the covariate. The tests use an incorrect representer `5`
with the correct regression, the minimal representer `2` with regression `1`, and a
nonminimal ambient representer taking values `1` and `3`. With both nuisance choices
incorrect, the moment is `12`, so the robustness hypotheses affect the answer.

Source: V. Chernozhukov, W. K. Newey and R. Singh, "A simple and general debiased machine
learning theorem with finite-sample guarantees", Biometrika 110 (2023), 257–264,
Section 3, Assumption 1, Lemma 1 and the following doubly robust estimating equation,
https://doi.org/10.1093/biomet/asac033.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.RieszRepresenter

open MeasureTheory
open WantedExt.Biology.RieszRepresenterWanted
open scoped ENNReal

local instance : MeasurableSpace Bool := ⊤

private noncomputable def law : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance law_probability : IsProbabilityMeasure law := by
  constructor
  simp only [law, smul_apply, add_apply, measure_univ]
  norm_num only [one_div, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem integral_law (f : Bool → ℝ) :
    (∫ w, f w ∂law) = (f false + f true) / 2 := by
  rw [law, integral_smul_measure, integral_add_measure
    (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp [integral_dirac, smul_eq_mul, div_eq_mul_inv]
  ring

private def outcome (w : Bool) : ℝ := if w then 4 else 2

private noncomputable def jointLaw : Measure (Bool × Bool) := law.prod law

private instance jointLaw_probability : IsProbabilityMeasure jointLaw := by
  unfold jointLaw
  infer_instance

private theorem covariate_preserving : MeasurePreserving Prod.fst jointLaw law :=
  measurePreserving_fst

private def jointOutcome (ω : Bool × Bool) : ℝ :=
  outcome ω.1 + if ω.2 then 1 else -1

private theorem jointOutcome_memLp : MemLp jointOutcome 2 jointLaw := by
  apply MemLp.of_bound (measurable_of_finite jointOutcome).aestronglyMeasurable 5
  apply Filter.Eventually.of_forall
  rintro ⟨w, e⟩
  cases w <;> cases e <;> norm_num [jointOutcome, outcome]

private theorem integral_jointLaw (f : Bool × Bool → ℝ) :
    (∫ ω, f ω ∂jointLaw) =
      (f (false, false) + f (false, true) + f (true, false) + f (true, true)) / 4 := by
  rw [jointLaw, law, Measure.prod_smul_left, Measure.prod_smul_right]
  simp only [Measure.prod_add, Measure.add_prod, Measure.dirac_prod_dirac,
    integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, smul_eq_mul]
  norm_num
  ring

example : ¬ ∃ f : Bool → ℝ, jointOutcome = f ∘ Prod.fst := by
  rintro ⟨f, hf⟩
  have h0 := congrFun hf (false, false)
  have h1 := congrFun hf (false, true)
  norm_num [jointOutcome, outcome, Function.comp_def] at h0 h1
  linarith

private noncomputable def nuisance : Submodule ℝ (Lp ℝ 2 law) :=
  (Lp.constₗ 2 law ℝ).range

private noncomputable def regression (c : ℝ) : nuisance :=
  ⟨Lp.constₗ 2 law ℝ c, ⟨c, rfl⟩⟩

private theorem regression_ae (c : ℝ) :
    (regression c : Lp ℝ 2 law) =ᵐ[law] fun _ => c :=
  Lp.coeFn_const 2 law c

private theorem regression_pullback_ae (c : ℝ) :
    (fun ω : Bool × Bool => (regression c : Lp ℝ 2 law) ω.1) =ᵐ[jointLaw] fun _ => c :=
  covariate_preserving.quasiMeasurePreserving.ae (regression_ae c)

private noncomputable def momentFunctional (γ : nuisance) (w : Bool) : ℝ :=
  2 * (γ : Lp ℝ 2 law) w

private theorem functional_eq (γ : nuisance) :
    (∫ w, momentFunctional γ w ∂law) =
      inner ℝ (Lp.constₗ 2 law ℝ 2) (γ : Lp ℝ 2 law) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 law (2 : ℝ)] with w hw
  change 2 * (γ : Lp ℝ 2 law) w =
    inner ℝ ((Lp.constₗ 2 law ℝ 2) w) ((γ : Lp ℝ 2 law) w)
  change (Lp.constₗ 2 law ℝ 2) w = 2 at hw
  rw [hw]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem represents_two :
    Represents law nuisance momentFunctional (regression 2 : Lp ℝ 2 law) := by
  intro γ
  rw [functional_eq]
  change inner ℝ (regression 2 : Lp ℝ 2 law) (γ : Lp ℝ 2 law) = _
  simp only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem mean_square_bound (γ : nuisance) :
    (∫⁻ w, ENNReal.ofReal (momentFunctional γ w ^ 2) ∂law) ≤
      ENNReal.ofReal (4 * (∫ w, (γ : Lp ℝ 2 law) w ^ 2 ∂law) ^ (1 : ℝ)) := by
  have hf : MemLp (momentFunctional γ) 2 law := (Lp.memLp (γ : Lp ℝ 2 law)).const_mul 2
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (Filter.Eventually.of_forall fun w => sq_nonneg (momentFunctional γ w)), Real.rpow_one]
  apply le_of_eq
  congr 1
  calc
    (∫ w, momentFunctional γ w ^ 2 ∂law) =
        ∫ w, 4 * (γ : Lp ℝ 2 law) w ^ 2 ∂law := by
      congr 1
      funext w
      dsimp only [momentFunctional]
      ring
    _ = _ := integral_const_mul _ _

private theorem model_result :
    (∀ γ : nuisance, MemLp (momentFunctional γ) 2 law ∧ Integrable (momentFunctional γ) law ∧
      Integrable (fun ω => momentFunctional γ ω.1) jointLaw) ∧
    (∀ (γ : nuisance) (α : Lp ℝ 2 law),
      Integrable (fun w => α w * (γ : Lp ℝ 2 law) w) law ∧
      Integrable (fun ω => momentFunctional γ ω.1 + α ω.1 *
        (jointOutcome ω - (γ : Lp ℝ 2 law) ω.1)) jointLaw) ∧
    ∃ F : nuisance.topologicalClosure →L[ℝ] ℝ,
      (∀ γ : nuisance, F (nuisance.inclusion nuisance.le_topologicalClosure γ) =
        ∫ w, momentFunctional γ w ∂law) ∧
      let αmin := (InnerProductSpace.toDual ℝ nuisance.topologicalClosure).symm F
      let ℓ := F.comp ((nuisance.inclusion nuisance.le_topologicalClosure).mkContinuous 1
        (by intro γ; simp))
      Represents law nuisance momentFunctional (αmin : Lp ℝ 2 law) ∧
      (∀ β : nuisance.topologicalClosure,
        Represents law nuisance momentFunctional (β : Lp ℝ 2 law) → β = αmin) ∧
      (∀ α : Lp ℝ 2 law, Represents law nuisance momentFunctional α →
        nuisance.topologicalClosure.orthogonalProjectionOnto α = αmin ∧ ‖αmin‖ ≤ ‖α‖) ∧
      ‖αmin‖ = ‖ℓ‖ ∧ ‖ℓ‖ ≤ Real.sqrt 4 ∧
      ((∀ α : nuisance, (∫ ω, (α : Lp ℝ 2 law) ω.1 *
          (jointOutcome ω - (regression 3 : Lp ℝ 2 law) ω.1) ∂jointLaw) = 0) →
        ∀ γ α : nuisance,
          6 = (∫ ω, momentFunctional (regression 3) ω.1 + (α : Lp ℝ 2 law) ω.1 *
            (jointOutcome ω - (regression 3 : Lp ℝ 2 law) ω.1) ∂jointLaw) ∧
          6 = ∫ ω, momentFunctional γ ω.1 + (αmin : Lp ℝ 2 law) ω.1 *
            (jointOutcome ω - (γ : Lp ℝ 2 law) ω.1) ∂jointLaw) := by
  exact (exists_minimalRepresenter_and_doublyRobustMoment jointLaw law Prod.fst covariate_preserving
    jointOutcome jointOutcome_memLp nuisance (regression 3) momentFunctional 6
    (by
      rw [functional_eq, L2.inner_def]
      have heq : (fun w => inner ℝ ((Lp.constₗ 2 law ℝ 2) w)
          ((regression 3 : Lp ℝ 2 law) w)) =ᵐ[law] fun _ => (6 : ℝ) := by
        filter_upwards [regression_ae 2, regression_ae 3] with w h2 h3
        change inner ℝ ((regression 2 : Lp ℝ 2 law) w)
          ((regression 3 : Lp ℝ 2 law) w) = 6
        rw [h2, h3]
        norm_num [RCLike.inner_apply]
      rw [integral_congr_ae heq, integral_const, probReal_univ]
      norm_num)
    (by
      intro γ δ
      rw [functional_eq, functional_eq, functional_eq]
      exact inner_add_right _ _ _)
    (by
      intro c γ
      rw [functional_eq, functional_eq]
      exact inner_smul_right _ _ _)
    4 1 (by norm_num) (by norm_num)
    (fun γ => (Lp.aestronglyMeasurable (γ : Lp ℝ 2 law)).const_mul 2)
    mean_square_bound)

private noncomputable def population (γ : nuisance) (α : Lp ℝ 2 law) : ℝ :=
  ∫ ω, momentFunctional γ ω.1 + α ω.1 *
    (jointOutcome ω - (γ : Lp ℝ 2 law) ω.1) ∂jointLaw

private theorem population_constants (g a : ℝ) :
    population (regression g) (regression a : Lp ℝ 2 law) = 2 * g + a * (3 - g) := by
  unfold population
  have heq : (fun ω => momentFunctional (regression g) ω.1 +
      (regression a : Lp ℝ 2 law) ω.1 *
        (jointOutcome ω - (regression g : Lp ℝ 2 law) ω.1)) =ᵐ[jointLaw]
      fun ω => 2 * g + a * (jointOutcome ω - g) := by
    filter_upwards [regression_pullback_ae g, regression_pullback_ae a] with w hg ha
    dsimp only [momentFunctional]
    rw [hg, ha]
  rw [integral_congr_ae heq, integral_jointLaw]
  norm_num [jointOutcome, outcome]
  ring

private theorem residual_orthogonality (α : nuisance) :
    (∫ ω, (α : Lp ℝ 2 law) ω.1 *
      (jointOutcome ω - (regression 3 : Lp ℝ 2 law) ω.1) ∂jointLaw) = 0 := by
  obtain ⟨c, hc⟩ := α.property
  have hα : (α : Lp ℝ 2 law) =ᵐ[law] fun _ => c := by
    rw [← hc]
    exact Lp.coeFn_const 2 law c
  have heq : (fun ω => (α : Lp ℝ 2 law) ω.1 *
      (jointOutcome ω - (regression 3 : Lp ℝ 2 law) ω.1)) =ᵐ[jointLaw]
      fun ω => c * (jointOutcome ω - 3) := by
    filter_upwards [covariate_preserving.quasiMeasurePreserving.ae hα,
      regression_pullback_ae 3] with w hαw h3
    rw [hαw, h3]
  rw [integral_congr_ae heq, integral_jointLaw]
  norm_num [jointOutcome, outcome]

private theorem minimal_is_two (F : nuisance.topologicalClosure →L[ℝ] ℝ)
    (hu : ∀ β : nuisance.topologicalClosure,
      Represents law nuisance momentFunctional (β : Lp ℝ 2 law) →
        β = (InnerProductSpace.toDual ℝ nuisance.topologicalClosure).symm F) :
    (InnerProductSpace.toDual ℝ nuisance.topologicalClosure).symm F =
      nuisance.inclusion nuisance.le_topologicalClosure (regression 2) :=
  (hu _ represents_two).symm

private theorem minimal_norm_two (F : nuisance.topologicalClosure →L[ℝ] ℝ)
    (hu : ∀ β : nuisance.topologicalClosure,
      Represents law nuisance momentFunctional (β : Lp ℝ 2 law) →
        β = (InnerProductSpace.toDual ℝ nuisance.topologicalClosure).symm F) :
    ‖(InnerProductSpace.toDual ℝ nuisance.topologicalClosure).symm F‖ = 2 := by
  rw [minimal_is_two F hu]
  change ‖(Lp.const 2 law) (2 : ℝ)‖ = 2
  rw [Lp.norm_const _ _ _ (by norm_num), probReal_univ]
  norm_num

example : ∃ αmin : Lp ℝ 2 law,
    Represents law nuisance momentFunctional αmin ∧ ‖αmin‖ = 2 ∧
      population (regression 3) (regression 5) = 6 ∧
      population (regression 1) αmin = 6 := by
  obtain ⟨F, _, hrep, hu, _, _, _, hdr⟩ := model_result.2.2
  have h := hdr residual_orthogonality (regression 1) (regression 5)
  exact ⟨_, hrep, minimal_norm_two F hu, h.1.symm, h.2.symm⟩

example : population (regression 1) (regression 5) = 12 := by
  rw [population_constants]
  norm_num

private def rampFunction (w : Bool) : ℝ := if w then 3 else 1

private theorem ramp_memLp : MemLp rampFunction 2 law := by
  apply MemLp.of_bound (measurable_of_finite rampFunction).aestronglyMeasurable 3
  apply Filter.Eventually.of_forall
  intro w
  cases w <;> norm_num [rampFunction]

private noncomputable def ramp : Lp ℝ 2 law := ramp_memLp.toLp rampFunction

private theorem ramp_integral : (∫ w, ramp w ∂law) = 2 := by
  unfold ramp
  rw [integral_congr_ae ramp_memLp.coeFn_toLp, integral_law]
  norm_num [rampFunction]

private theorem ramp_represents : Represents law nuisance momentFunctional ramp := by
  intro γ
  obtain ⟨c, hc⟩ := γ.property
  have hγ : (γ : Lp ℝ 2 law) =ᵐ[law] fun _ => c := by
    rw [← hc]
    exact Lp.coeFn_const 2 law c
  have hm : momentFunctional γ =ᵐ[law] fun _ => 2 * c := by
    filter_upwards [hγ] with w hw
    exact congrArg (2 * ·) hw
  have hp : (fun w => ramp w * (γ : Lp ℝ 2 law) w) =ᵐ[law]
      fun w => ramp w * c := by
    filter_upwards [hγ] with w hw
    rw [hw]
  rw [integral_congr_ae hm, integral_const, probReal_univ, one_smul,
    integral_congr_ae hp, integral_mul_const, ramp_integral]

private theorem ramp_norm_sq : ‖ramp‖ ^ 2 = 5 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have heq : (fun w => inner ℝ (ramp w) (ramp w)) =ᵐ[law]
      fun w => rampFunction w ^ 2 := by
    filter_upwards [ramp_memLp.coeFn_toLp] with w hw
    change ramp w = rampFunction w at hw
    simp only [hw, RCLike.inner_apply, conj_trivial, pow_two]
  rw [integral_congr_ae heq, integral_law]
  norm_num [rampFunction]

example : ∃ αmin : nuisance.topologicalClosure,
    Represents law nuisance momentFunctional (αmin : Lp ℝ 2 law) ∧
      nuisance.topologicalClosure.orthogonalProjectionOnto ramp = αmin ∧
      ‖αmin‖ < ‖ramp‖ := by
  obtain ⟨F, _, hrep, hu, hproj, _, _, _⟩ := model_result.2.2
  refine ⟨_, hrep, (hproj ramp ramp_represents).1, ?_⟩
  rw [minimal_norm_two F hu]
  nlinarith [ramp_norm_sq, norm_nonneg ramp]

example : Integrable (momentFunctional (regression 1)) law ∧
    Integrable (fun ω => momentFunctional (regression 1) ω.1 +
      ramp ω.1 * (jointOutcome ω - (regression 1 : Lp ℝ 2 law) ω.1)) jointLaw := by
  exact ⟨(model_result.1 (regression 1)).2.1,
    (model_result.2.1 (regression 1) ramp).2⟩

end DomainsTest.Biology.Epidemiology.RieszRepresenter
