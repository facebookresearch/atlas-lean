/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import DomainsTest.Biology.CancerGenomics.LactateDamageControl
import Domains.Biology.CancerGenomics.LactateDamageControlWeakSolutionEnergyBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the energy bound of the lactate–damage model

* `model₁` is `model₀` with death rate `g = 1` and initial density `φ₀ = 1`. With the control
  `control₁ = (0, 1)`, which is bounded by `1` and has a positive second component, it has the weak
  solution `state₁`, whose density `φ(t, x) = exp (-t)` changes in time
  (`isWeakSolution_state₁`).
* `weakSolution_energyBound` applies to `state₁`, and its constant is positive because `∂ₜφ ≠ 0`.
* For the controls of one bounded set with `χ₂ ≥ 0`, one constant bounds the lactate almost
  everywhere on `Q` and `‖∂ₜφ‖_{L²(Q)}` of all weak solutions, and the density has third spatial
  weak derivatives in `L²(Q)`.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.LactateDamageControlWeakSolutionEnergyBound

open MeasureTheory Set Filter
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.LactateDamageControl
open DomainsTest.Biology.CancerGenomics.LactateDamageControl
open WantedExt.Biology.CancerGenomics.LactateDamageControlWanted (weakSolution_energyBound)

/-- The model `model₀` with death rate `g = 1` and initial density `φ₀ = 1`. -/
noncomputable def model₁ : Model 2 := { model₀ with g := fun _ _ => 1, φ₀ := fun _ => 1 }

theorem model₁_hypotheses : model₁.Hypotheses :=
  { model₀_hypotheses with
    g_lipschitz := ⟨0, LipschitzWith.const 1⟩
    g_contDiff := contDiff_const
    g_bounds := ⟨1, one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
    φ₀_mem := memNeumannH2_const disk.isBounded.measure_lt_top 1
    φ₀_bounds := ae_of_all _ fun _ => ⟨zero_le_one, le_rfl⟩ }

/-- The control `χ₁ = 0`, `χ₂ = 1`. -/
noncomputable def control₁ : (ℝ → E 2 → ℝ) × (ℝ → E 2 → ℝ) := (fun _ _ => 0, fun _ _ => 1)

theorem controlBound_control₁ : model₁.ControlBound 1 control₁ :=
  ⟨⟨fun _ _ _ => 0, fun i => isSliceDeriv_zero _ _ i, by simp [control₁]⟩,
    aestronglyMeasurable_const, ae_of_all _ fun _ => by simp [control₁]⟩

/-- The state `state₀` with density `φ(t, x) = exp (-t)`. -/
noncomputable def state₁ : State 2 :=
  { state₀ with φ := fun t _ => Real.exp (-t), φt := fun t _ => -Real.exp (-t) }

theorem memLp_exp (c : ℝ) : MemLp (Function.uncurry fun (t : ℝ) (_ : E 2) => c * Real.exp (-t)) 2
    (volume.restrict (cylinder 1 disk.carrier)) := by
  have : IsFiniteMeasure (volume.restrict (cylinder 1 disk.carrier)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_cylinder_lt_top disk 1⟩
  refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) |c| ?_
  refine (ae_restrict_iff' (disk.measurableSet_cylinder 1)).2 (ae_of_all _ fun y hy => ?_)
  simp only [Function.uncurry, norm_mul, Real.norm_eq_abs, Real.abs_exp]
  exact mul_le_of_le_one_right (abs_nonneg c) (Real.exp_le_one_iff.2 (by linarith [hy.1.1]))

theorem memLp_φ : MemLp (Function.uncurry state₁.φ) 2
    (volume.restrict (cylinder 1 disk.carrier)) := by
  have h := memLp_exp 1
  simp only [one_mul] at h
  exact h

theorem memLp_φt : MemLp (Function.uncurry state₁.φt) 2
    (volume.restrict (cylinder 1 disk.carrier)) := by
  have h := memLp_exp (-1)
  simp only [neg_mul, one_mul] at h
  exact h

theorem isWeakSolution_state₁ : model₁.IsWeakSolution control₁ state₁ :=
  { isWeakSolution_state₀ with
    φ_time := by
      refine ⟨memLp_φt, fun t ht => ae_of_all _ fun x => ?_⟩
      change Real.exp (-t) = 1 + ∫ s in Ioc 0 t, -Real.exp (-s)
      rw [← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_neg fun s => Real.exp s]
      simp
    φ_grad := fun i => ⟨memLp_φ, MemLp.zero',
      ae_of_all _ fun t => isWeakPartialDerivOn_const i _⟩
    φ_bounds := by
      refine (ae_restrict_iff' (disk.measurableSet_cylinder 1)).2 (ae_of_all _ fun y hy => ?_)
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith [hy.1.1])⟩
    φ_eq := ae_of_all _ fun t η _ => by
      simp [state₁, state₀, control₁, model₁, model₀, Model.source]
    σ_eq := fun t _ η _ => by simp [state₁, state₀, control₁, model₁, model₀, Model.uptake]
    u_eq := isWeakSolution_state₀.u_eq
    z_eq := isWeakSolution_state₀.z_eq }

/-- The bound applies to the decaying density under the control `(0, 1)`, and its constant is
positive. -/
example : ∃ C : ℝ, 0 < C ∧ model₁.EnergyBound C state₁ ∧
    ∀ᵐ y ∂(volume.restrict (cylinder model₁.T model₁.dom.carrier)), state₁.σ y.1 y.2 ≤ C := by
  obtain ⟨C, hC⟩ := weakSolution_energyBound model₁ model₁_hypotheses disk_contDiff_three 1
  obtain ⟨h, hσ⟩ := hC control₁ state₁ controlBound_control₁
    (ae_of_all _ fun _ => zero_le_one) isWeakSolution_state₁
  refine ⟨C, ?_, h, hσ⟩
  by_contra hneg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, h1, _⟩, _⟩ := h
  rw [ENNReal.ofReal_of_nonpos (not_lt.1 hneg), nonpos_iff_eq_zero] at h1
  have h2 := (eLpNorm_eq_zero_iff (by norm_num)).1 h1
  have h3 : volume.restrict (cylinder 1 disk.carrier) univ = 0 := by
    refine measure_mono_null (fun y _ => ?_) h2
    simp [Function.uncurry, state₁]
  rw [Measure.restrict_apply_univ, volume_cylinder_disk] at h3
  simp [Real.pi_pos.not_ge] at h3

/-- One constant bounds the lactate almost everywhere on `Q` and the `L²(Q)` norm of `∂ₜφ` for
all weak solutions of `model₁` with controls in the bounded set of radius `R` and `χ₂ ≥ 0`, and
the density has third spatial weak derivatives. -/
example (R : ℝ) : ∃ C : ℝ, ∀ (χ : (ℝ → E 2 → ℝ) × (ℝ → E 2 → ℝ)) (s : State 2),
    model₁.ControlBound R χ →
    (∀ᵐ y ∂(volume.restrict (cylinder model₁.T model₁.dom.carrier)), 0 ≤ χ.2 y.1 y.2) →
    model₁.IsWeakSolution χ s →
      (∀ᵐ y ∂(volume.restrict (cylinder model₁.T model₁.dom.carrier)), s.σ y.1 y.2 ≤ C) ∧
      model₁.dom.l2Q model₁.T s.φt ≤ ENNReal.ofReal C ∧
      ∀ i j k, ∃ g, model₁.dom.IsSliceDeriv model₁.T k (s.D2φ i j) g := by
  obtain ⟨C, hC⟩ := weakSolution_energyBound model₁ model₁_hypotheses disk_contDiff_three R
  refine ⟨C, fun χ s hχ hχ₂ hs => ?_⟩
  obtain ⟨⟨_, D3φ, _, _, _, _, h3, _, _, _, hφ, _⟩, hσ⟩ := hC χ s hχ hχ₂ hs
  exact ⟨hσ, hφ.2.1, fun i j k => ⟨D3φ i j k, h3 i j k⟩⟩

end DomainsTest.Biology.CancerGenomics.LactateDamageControlWeakSolutionEnergyBound
