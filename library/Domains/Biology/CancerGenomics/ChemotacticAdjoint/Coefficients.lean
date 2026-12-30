/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Representatives
public import Domains.Biology.CancerGenomics.ChemotacticTumourControl
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Coefficients of the tumour adjoint system

Separation and continuity of the phase on the closed cylinder keep the second
derivative of the potential bounded there. Evaluate the terminal phase by the
same continuous representative. Only essential bounds on the control and the
other two state fields are used in the multipliers.
-/

open MeasureTheory Set Filter
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

namespace Domains.Biology.CancerGenomics.ChemotacticAdjoint

noncomputable section

variable {M : Model} {c : CostData} {ū : Control} {μb φb σb : SpaceTime → ℝ}

/-- Agreement of the abstract data with the model along the given state, including
the two weighted tracking errors. -/
public structure Matches (M : Model) (c : CostData) (ū : Control)
    (μb φb σb : SpaceTime → ℝ) (D : Data M.Ω M.T) : Prop where
  /-- Reciprocal first time coefficient. -/
  a : D.a = M.α⁻¹
  /-- Reciprocal middle time coefficient. -/
  b : D.b = M.β⁻¹
  /-- Chemotaxis coefficient. -/
  chi : D.χ = M.χ
  /-- Proliferation coefficient. -/
  A : ∀ z, D.A.val z = M.P (φb z)
  /-- Second derivative of the potential. -/
  B : ∀ z, D.B.val z = iteratedDeriv 2 M.F (φb z)
  /-- Derivative of the control term. -/
  H : ∀ z, D.H.val z = deriv M.h (φb z) * ū.1 z
  /-- Coefficient of the outer difference from differentiating the proliferation term. -/
  J : ∀ z, D.J.val z = M.χ * M.P (φb z) -
    deriv M.P (φb z) * M.coupling (μb z) (φb z) (σb z)
  /-- Distributed tracking error with its cost weight. -/
  source : ⇑D.source =ᵐ[volume.restrict M.Q] fun z => c.b₁ * (φb z - c.targetQ z)
  /-- Terminal tracking error with its cost weight and the reciprocal time coefficient. -/
  terminal : ⇑D.terminal =ᵐ[volume.restrict M.Ω]
    fun x => M.β⁻¹ * (c.b₂ * (φb (x, M.T) - c.targetΩ x))

private theorem on_closure {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasureSpace X] [BorelSpace X] {s : Set X} {f : X → ℝ}
    (hs : Bornology.IsBounded s) (hf : ContinuousOn f (closure s)) :
    MemLp f ∞ (volume.restrict s) := by
  have hc := hs.isCompact_closure
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf
  exact (memLp_top_of_bound (hf.aestronglyMeasurable hc.measurableSet) C
    ((ae_restrict_mem hc.measurableSet).mono hC)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)

private theorem second (hM : M.Assumptions) :
    ContinuousOn (iteratedDeriv 2 M.F) M.interval := by
  have ho : IsOpen M.interval :=
    (isOpen_lt continuous_const continuous_coe_real_ereal).inter
      (isOpen_lt continuous_coe_real_ereal continuous_const)
  have hf : ContDiffOn ℝ 5 M.F M.interval :=
    hM.F₁_contDiffOn.add hM.F₂_contDiff.contDiffOn
  have hd : ContDiffOn ℝ 4 (deriv M.F) M.interval := hf.deriv_of_isOpen ho (by norm_num)
  have hdd : ContDiffOn ℝ 3 (deriv (deriv M.F)) M.interval :=
    hd.deriv_of_isOpen ho (by norm_num)
  simpa [iteratedDeriv_succ] using hdd.continuousOn

private theorem trace (hM : M.Assumptions) (hφ : ContinuousOn φb (closure M.Q)) :
    MemLp (fun x => φb (x, M.T)) 2 (volume.restrict M.Ω) := by
  have hb := hM.domain.isBounded
  let : IsFiniteMeasure (volume.restrict M.Ω) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  refine (on_closure hb (hφ.comp (continuous_id.prodMk continuous_const).continuousOn
    ?_)).mono_exponent le_top
  intro x hx
  simp only [Model.Q, cylinder, closure_prod_eq, closure_Ioo hM.T_pos.ne]
  exact ⟨hx, hM.T_pos.le, le_rfl⟩

/-- For a model satisfying its assumptions, the cost hypotheses, an admissible
control and a strong state give matching bounded multipliers and L² data. -/
public theorem exists_matches (hM : M.Assumptions) (hc : c.Assumptions M)
    {B : ControlBox} (hū : ū ∈ M.admissibleControls B) (hy : M.IsStateSolution ū μb φb σb) :
    ∃ D, Matches M c ū μb φb σb D := by
  obtain ⟨_, hμ, hσ, hφ, hsep⟩ := hy
  have hb : Bornology.IsBounded M.Q := hM.domain.isBounded.prod
    (Metric.isBounded_Ioo _ _)
  let : IsFiniteMeasure (volume.restrict M.Q) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hf := on_closure hb hφ
  have ha := on_closure hb (hM.P_contDiff.continuous.comp_continuousOn hφ)
  have hd := on_closure hb ((second hM).comp hφ hsep)
  have hp := on_closure hb
    ((hM.P_contDiff.continuous_deriv (by norm_num)).comp_continuousOn hφ)
  have hh := on_closure hb
    ((hM.h_contDiff.continuous_deriv (by norm_num)).comp_continuousOn hφ)
  have hu : MemLp (fun z => deriv M.h (φb z) * ū.1 z) ∞ (volume.restrict M.Q) :=
    hh.mul hū.1
  have ht : MemLp (fun z => M.coupling (μb z) (φb z) (σb z)) ∞ (volume.restrict M.Q) :=
    (hσ.add (((memLp_const (1 : ℝ)).sub hf).const_mul M.χ)).sub hμ
  have hj := (ha.const_mul M.χ).sub (hp.mul ht)
  have hs := ((hf.mono_exponent le_top).sub hc.targetQ_memLp).const_mul c.b₁
  have hz := (((trace hM hφ).sub hc.targetΩ_memLp).const_mul c.b₂).const_mul M.β⁻¹
  rw [Model.Q, cylinder_volume] at ha hd hu hj hs
  refine ⟨⟨_, _, M.χ, inv_pos.mpr hM.α_pos, inv_pos.mpr hM.β_pos, ⟨_, ha⟩,
    ⟨_, hd⟩, ⟨_, hu⟩, ⟨_, hj⟩, hs.toLp _, hz.toLp _⟩, rfl, rfl, rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, hz.coeFn_toLp⟩
  rw [Model.Q, cylinder_volume]
  exact hs.coeFn_toLp

end

end Domains.Biology.CancerGenomics.ChemotacticAdjoint
