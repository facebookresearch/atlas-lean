/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryDrugInjectionImmuneEventuallyGe
public import DomainsTest.Biology.CancerGenomics.BoundaryDrugInjection
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The eventual lower bound of the immune density on the unit interval

With unit rates, the immune source `s ≡ 1` and the initial immune density `I₀ ≡ 1` (`modelI`), the
steady state `I ≡ 1`, `N = T = U = 0` (`stateI`) is a global weak solution for the zero injection
rate, bounded by `1`. So the hypotheses of `immune_eventually_ge` hold together at a nonzero state,
and there an eventual lower bound is at most `1`. The zero state, a global weak solution when the
source and the initial data vanish, has no positive eventual lower bound.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.BoundaryDrugInjection

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (cylMeasure lateralMeasure)
open Domains.Biology.CancerGenomics.BoundaryDrugInjection
open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (immune_eventually_ge)

local notation "Ω₁" => Metric.ball (0 : E 1) 1

/-- `model₀` with the immune source `s ≡ 1` and the initial immune density `I₀ ≡ 1`. -/
noncomputable def modelI : Model 1 :=
  { model₀ with s := fun _ _ => 1, init := fun j _ => if j = 2 then 1 else 0 }

/-- The steady state `I ≡ 1`, `N = T = U = 0`. -/
def stateI : State 1 := { state₀ 1 with I := fun _ _ => 1 }

theorem modelI_hypotheses : modelI.Hypotheses 1 1 1 1 :=
  { model₀_hypotheses with
    init_memLp := fun _ => memLp_top_const _
    init_nonneg := fun j => ae_of_all _ fun _ => by
      change (0 : ℝ) ≤ if j = 2 then 1 else 0
      split_ifs <;> norm_num }

theorem densities_stateI (t : ℝ) (x : E 1) : stateI.densities t x = ![0, 0, 1, 0] := rfl

theorem reaction_stateI (j : Fin 4) (t : ℝ) (x : E 1) :
    modelI.reaction t x (stateI.densities t x) j = 0 := by
  fin_cases j <;> norm_num [densities_stateI, Model.reaction, modelI, model₀, normalRate,
    tumourRate, immuneRate, drugRate, rates₁]

theorem boundedBy_stateI : stateI.BoundedBy Ω₁ 1 := fun t _ => ae_of_all _ fun x j => by
  rw [densities_stateI]
  fin_cases j <;> norm_num

/-- A constant solves the weak equation on every horizon when the reaction and the flux vanish. -/
theorem isWeakEquation_const_horizon {τ : ℝ} (c : ℝ) (a : ℝ → E 1 → ℝ) {Z₀ : E 1 → ℝ}
    {F g : ℝ → E 1 → ℝ} (hZ₀ : ∀ x, Z₀ x = c) (hF : ∀ t x, F t x = 0) (hg : ∀ t x, g t x = 0) :
    IsWeakEquation τ Ω₁ a (fun _ _ => c) (fun _ _ _ => 0) Z₀ F g := by
  refine ⟨⟨memLp_const c, fun _ => MemLp.zero', ae_of_all _ fun _ i =>
    isWeakPartialDerivOn_const i c⟩,
    ⟨fun _ _ => memLp_const c, fun _ _ => by simp [tendsto_const_nhds]⟩,
    ae_of_all _ fun x => (hZ₀ x).symm, fun θ hθ ζ _ _ _ _ => ?_⟩
  have hθ₀ : ∫ t in Ioo 0 τ, deriv θ t = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h => ht (hθ.2.2 (tsupport_deriv_subset h))]
    exact integral_eq_zero_of_hasDerivAt_of_integrable
      (fun t => (hθ.1.differentiable (by simp) t).hasDerivAt)
      ((hθ.1.continuous_deriv (by simp)).integrable_of_hasCompactSupport hθ.2.1.deriv)
      (hθ.1.continuous.integrable_of_hasCompactSupport hθ.2.1)
  have h := integral_prod_mul (μ := volume.restrict (Ioo 0 τ)) (ν := volume.restrict Ω₁) (deriv θ) ζ
  rw [hθ₀, zero_mul, ← cylMeasure_eq_prod] at h
  simp only [hF, hg, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero, add_zero,
    integral_zero, integral_neg, mul_right_comm _ c, integral_mul_const, h, neg_zero]

theorem isGlobalWeakSolution_stateI : modelI.IsGlobalWeakSolution (fun _ _ => 0) stateI := by
  intro τ _
  refine ⟨fun t _ => ae_of_all _ fun x j => ?_, ⟨1, fun t ht => boundedBy_stateI t ht.1⟩,
    isL2H1Trace_zero τ Ω₁,
    isWeakEquation_const_horizon 0 _ (fun _ => rfl) (reaction_stateI 0) (fun _ _ => rfl),
    isWeakEquation_const_horizon 0 _ (fun _ => rfl) (reaction_stateI 1) (fun _ _ => rfl),
    isWeakEquation_const_horizon 1 _ (fun _ => rfl) (reaction_stateI 2) (fun _ _ => rfl),
    isWeakEquation_const_horizon 0 _ (fun _ => rfl) (reaction_stateI 3) (fun _ _ => zero_mul _)⟩
  rw [densities_stateI]
  fin_cases j <;> norm_num

theorem inputBound_modelI (τ : ℝ) : modelI.InputBound (fun _ _ => 0) τ 1 := by
  refine ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, ae_of_all _ fun _ => le_rfl,
    ae_of_all _ fun _ => zero_le_one, ?_⟩
  have h₀ : eLpNorm (Function.uncurry fun (_ : ℝ) (_ : E 1) => (0 : ℝ)) ⊤
      (lateralMeasure τ Ω₁) = 0 := eLpNorm_zero
  have hs : AEStronglyMeasurable (Function.uncurry modelI.s) (cylMeasure τ Ω₁) :=
    aestronglyMeasurable_const
  have h₁ : eLpNorm (Function.uncurry modelI.s) ⊤ (cylMeasure τ Ω₁) ≤ ENNReal.ofReal 1 := by
    rw [eLpNorm_exponent_top hs]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun _ => by simp [modelI, Function.uncurry])
  exact (add_le_add h₀.le h₁).trans (zero_add _).le

theorem immune_lower_bound_stateI : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
    ∃ t₁ : ℝ, ∀ t, t₁ ≤ t → ∀ᵐ x ∂volume.restrict Ω₁, γ ≤ stateI.I t x := by
  obtain ⟨γ, hγ, t₁, h⟩ := immune_eventually_ge modelI modelI_hypotheses (fun _ _ => 0)
    (fun τ _ => inputBound_modelI τ) inputVanishes_zero one_pos
    (fun _ => ae_of_all _ fun _ => le_rfl) ⟨1, one_pos, ae_of_all _ fun _ => by simp [modelI]⟩
    stateI isGlobalWeakSolution_stateI boundedBy_stateI
  have : (ae (volume.restrict modelI.Ω)).NeBot := ae_neBot.2 restrict_ball_ne_zero
  obtain ⟨x, hx⟩ := (h t₁ le_rfl).exists
  exact ⟨γ, hγ, hx, t₁, h⟩

theorem not_immune_lower_bound_state₀ : ¬ ∃ γ : ℝ, 0 < γ ∧
    ∃ t₁ : ℝ, ∀ t, t₁ ≤ t → ∀ᵐ x ∂volume.restrict Ω₁, γ ≤ (state₀ 1).I t x := by
  rintro ⟨γ, hγ, t₁, h⟩
  have : (ae (volume.restrict Ω₁)).NeBot := ae_neBot.2 restrict_ball_ne_zero
  obtain ⟨x, hx⟩ := (h t₁ le_rfl).exists
  exact hγ.not_ge hx

end DomainsTest.Biology.CancerGenomics.BoundaryDrugInjection
