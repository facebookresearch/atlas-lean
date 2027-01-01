/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.CancerGenomics.BoundaryDrugInjectionTumourDecay
public import DomainsTest.Biology.CancerGenomics.BoundaryDrugInjection

/-! # Tumour decay on the unit interval

The spatially constant state with `N = U = 0`, `T = e^{-t} / 8` and `I = 2 - e^{-t} / 8` solves the
model with unit rates, zero injection and the immune source `source t`. It satisfies every
hypothesis of `tumour_exponential_decay`, with `R₀ = 1` and `γ = 15 / 8`.
-/

open MeasureTheory Set Function
open scoped ENNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (cylMeasure)
open Domains.Biology.CancerGenomics.BoundaryDrugInjection
open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted

namespace DomainsTest.Biology.CancerGenomics.BoundaryDrugInjection

local notation "Ω₁" => Metric.ball (0 : E 1) 1

noncomputable def tumour (t : ℝ) : ℝ := Real.exp (-t) / 8

noncomputable def immune (t : ℝ) : ℝ := 2 - tumour t

noncomputable def source (t : ℝ) : ℝ :=
  tumour t + immune t ^ 2 + immune t * tumour t ^ 2 / (1 + tumour t)

noncomputable def modelDecay : Model 1 :=
  { model₀ with s := fun t _ => source t, init := ![0, fun _ => 1 / 8, fun _ => 15 / 8, 0] }

noncomputable def stateDecay : State 1 :=
  { state₀ 1 with T := fun t _ => tumour t, I := fun t _ => immune t }

theorem tumour_pos (t : ℝ) : 0 < tumour t := div_pos (Real.exp_pos _) (by norm_num)

theorem tumour_le {t : ℝ} (ht : 0 ≤ t) : tumour t ≤ 1 / 8 := by
  have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold tumour
  linarith

theorem tumour_contDiff : ContDiff ℝ ∞ tumour := by
  unfold tumour
  fun_prop

theorem deriv_tumour (t : ℝ) : deriv tumour t = -tumour t := by
  have h : HasDerivAt tumour (Real.exp (-t) * -1 / 8) t := (hasDerivAt_neg t).exp.div_const 8
  rw [h.deriv, tumour]
  ring

theorem source_mem {t : ℝ} (ht : 0 ≤ t) : source t ∈ Icc 3 5 := by
  have h0 := tumour_pos t
  have h1 := tumour_le ht
  have h2 : 0 ≤ immune t * tumour t ^ 2 / (1 + tumour t) := by
    unfold immune
    exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  have h3 : immune t * tumour t ^ 2 / (1 + tumour t) ≤ 1 / 8 := by
    unfold immune
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : immune t = 2 - tumour t := rfl
  constructor <;> unfold source <;> nlinarith

theorem modelDecay_hypotheses : modelDecay.Hypotheses 1 1 1 1 := by
  have h := model₀_hypotheses
  refine ⟨h.domain, h.rates_pos, h.heaviside, h.a₀_mem, h.d_measurable, h.d_contDiffOn, h.d_bounded,
    h.d_ge, h.r_measurable, h.r_lipschitz, h.r_bounds, fun j => ?_, fun j => ?_, h.k₂_measurable,
    h.k₂_bounds⟩
  · fin_cases j
    exacts [memLp_top_const 0, memLp_top_const _, memLp_top_const _, memLp_top_const 0]
  · refine ae_of_all _ fun x => ?_
    fin_cases j <;> norm_num [modelDecay]

/-- A function of time alone solves the no-flux equation with its derivative as source. -/
theorem isWeakEquation_time {τ : ℝ} (hτ : 0 < τ) (a : ℝ → E 1 → ℝ) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) {Z₀ : E 1 → ℝ} (hZ₀ : ∀ x, Z₀ x = β 0) {F : ℝ → E 1 → ℝ}
    (hF : ∀ t x, F t x = deriv β t) :
    IsWeakEquation τ Ω₁ a (fun t _ => β t) (fun _ _ _ => 0) Z₀ F fun _ _ => 0 := by
  have h := isWeakEquation_affine (α := fun _ => 0)
    MathlibExt.Analysis.PDE.NeumannCylinder.isSmoothBoundedDomain_ball hτ
    (isWeakEquation_zero τ Ω₁ a) (by simp) MemLp.zero' contDiff_const hβ
  rw [show Z₀ = fun x => β 0 from funext hZ₀, show F = fun t _ => deriv β t from
    funext fun t => funext fun x => hF t x]
  simpa using h

theorem densities_stateDecay (t : ℝ) (x : E 1) :
    stateDecay.densities t x = ![0, tumour t, immune t, 0] := rfl

theorem densities_stateDecay_mem {t : ℝ} (ht : 0 ≤ t) (x : E 1) (j : Fin 4) :
    stateDecay.densities t x j ∈ Icc 0 2 := by
  have h0 := tumour_pos t
  have h1 := tumour_le ht
  rw [densities_stateDecay]
  fin_cases j <;> constructor <;> simp [immune] <;> linarith

theorem reaction_stateDecay (t : ℝ) (x : E 1) :
    modelDecay.reaction t x (stateDecay.densities t x) = ![0, -tumour t, tumour t, 0] := by
  have h : 1 + tumour t ≠ 0 := (add_pos one_pos (tumour_pos t)).ne'
  rw [densities_stateDecay]
  ext j
  fin_cases j
  · simp [Model.reaction, normalRate]
  · simp [Model.reaction, modelDecay, model₀, tumourRate, rates₁, immune]
    ring
  · simp [Model.reaction, modelDecay, model₀, immuneRate, rates₁, source]
    unfold immune
    field_simp
    ring
  · simp [Model.reaction, drugRate]

theorem isGlobalWeakSolution_stateDecay :
    modelDecay.IsGlobalWeakSolution (fun _ _ => 0) stateDecay := by
  intro τ hτ
  have hI : ∀ t, deriv immune t = tumour t := fun t => by
    have h : deriv immune t = -deriv tumour t := by
      unfold immune
      exact deriv_const_sub 2
    rw [h, deriv_tumour, neg_neg]
  have hI' : ContDiff ℝ ∞ immune := contDiff_const.sub tumour_contDiff
  refine ⟨fun t ht => ae_of_all _ fun x j => (densities_stateDecay_mem ht.1 x j).1,
    ⟨2, fun t ht => ae_of_all _ fun x j => (densities_stateDecay_mem ht.1 x j).2⟩,
    isL2H1Trace_zero τ Ω₁, ?_, ?_, ?_, ?_⟩
  · exact isWeakEquation_time hτ _ (β := fun _ => 0) contDiff_const (fun _ => rfl) fun t x => by
      rw [reaction_stateDecay, deriv_const]
      rfl
  · exact isWeakEquation_time hτ _ tumour_contDiff (fun _ => by simp [modelDecay, tumour])
      fun t x => by rw [reaction_stateDecay, deriv_tumour]; rfl
  · exact isWeakEquation_time hτ _ hI' (fun _ => by norm_num [modelDecay, immune, tumour])
      fun t x => by rw [reaction_stateDecay, hI]; rfl
  · simp only [zero_mul]
    exact isWeakEquation_time hτ _ (β := fun _ => 0) contDiff_const (fun _ => rfl) fun t x => by
      rw [reaction_stateDecay, deriv_const]
      rfl

public theorem tumour_decay_witness : ∃ C' κ τ₁ : ℝ, 0 < C' ∧ 0 < κ ∧ ∀ t, τ₁ ≤ t →
    eLpNorm (fun _ : E 1 => Real.exp (-t) / 8) ⊤ (volume.restrict Ω₁) ≤
      ENNReal.ofReal (C' * Real.exp (-(κ * t))) := by
  have hs : ∀ τ : ℝ, ∀ᵐ z ∂cylMeasure τ Ω₁, z.1 ∈ Ioo 0 τ := fun τ =>
    (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)).mono fun z hz => hz.1
  refine tumour_exponential_decay modelDecay (β := 3) (γ := 15 / 8) (A₁ := 5) (C := 2)
    modelDecay_hypotheses (fun _ _ => 0) (fun τ _ => ?_) inputVanishes_zero (by norm_num)
    (fun τ => (hs τ).mono fun z hz => (source_mem hz.1.le).1)
    ⟨15 / 8, by norm_num, ae_of_all _ fun x => le_rfl⟩ stateDecay isGlobalWeakSolution_stateDecay
    (fun t ht => ae_of_all _ fun x j => (densities_stateDecay_mem ht x j).2)
    ⟨0, fun t ht => ae_of_all _ fun x => ?_⟩ (by norm_num [modelDecay, model₀, rates₁])
  · have hm : AEStronglyMeasurable (uncurry modelDecay.s) (cylMeasure τ Ω₁) := by
      have : Measurable source := by
        unfold source immune tumour
        fun_prop
      exact (this.comp measurable_fst).aestronglyMeasurable
    refine ⟨aestronglyMeasurable_const, hm, ae_of_all _ fun _ => le_rfl, (hs τ).mono fun z hz =>
      (by norm_num : (0 : ℝ) ≤ 3).trans (source_mem hz.1.le).1, ?_⟩
    rw [show uncurry (fun _ _ => 0 : ℝ → E 1 → ℝ) = 0 from rfl, eLpNorm_zero, zero_add]
    refine (eLpNorm_exponent_top hm).trans_le
      (eLpNormEssSup_le_of_ae_bound ((hs τ).mono fun z hz => ?_))
    have h := source_mem hz.1.le
    exact (Real.norm_of_nonneg ((by norm_num : (0 : ℝ) ≤ 3).trans h.1)).trans_le h.2
  · have := tumour_le ht
    change 15 / 8 ≤ 2 - tumour t
    linarith

end DomainsTest.Biology.CancerGenomics.BoundaryDrugInjection
