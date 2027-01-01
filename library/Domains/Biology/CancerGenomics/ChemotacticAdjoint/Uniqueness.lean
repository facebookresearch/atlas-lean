/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticAdjoint.EnergyInequality

/-!
# Uniqueness of the adjoint field values

Integrate the energy inequality over each final interval. Nonnegativity of
the integrated gradient terms leaves the remaining energy bounded by a
constant times its own later integral. This forces the entire energy to
vanish.
-/

open MeasureTheory Set Filter
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann

namespace Domains.Biology.CancerGenomics.ChemotacticAdjoint

noncomputable section

variable {Ω : Set (E 3)} {T : ℝ} {D : Data Ω T} {w : Fields Ω T}
local notation "I" => Ioo (0 : ℝ) T
local notation "μ" => Measure.restrict volume I

private theorem remove_gradient {f : ℝ → ℝ} (hf : Integrable f μ)
    (g : Fin 3 → SpaceTimeL2 Ω T) {c : ℝ} (hc : 0 ≤ c) (a : ℝ) :
    Integrable (fun t => f t + c * work g t) μ ∧
      later μ f a ≤ later μ (fun t => f t + c * work g t) a := by
  obtain ⟨hi, hn⟩ := work_integral g
  refine ⟨hf.add (hi.const_mul c), ?_⟩
  rw [later, later, integral_add hf.integrableOn (hi.const_mul c).integrableOn,
    integral_const_mul]
  exact le_add_of_nonneg_right (mul_nonneg hc (hn a))

private theorem zero_energy (hw : Homogeneous D w)
    (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T) : (∫ t in I, w.energy t) = 0 := by
  obtain ⟨X, Y, Z, C, hx, hy, hz, hc, he⟩ := hw.estimate hΩ hT
  refine integral_eq_zero_of_later_le w.energy_integrable w.energy_nonneg hc fun a => ?_
  obtain ⟨hp, h₁⟩ := remove_gradient w.energy_integrable w.dp hx a
  obtain ⟨hq, h₂⟩ := remove_gradient hp w.dq hy a
  obtain ⟨hr, h₃⟩ := remove_gradient hq w.dr hz a
  refine h₁.trans (h₂.trans (h₃.trans ?_))
  rw [later, later, ← integral_const_mul]
  exact integral_mono_ae hr.integrableOn
    ((later_integrable w.energy_integrable).const_mul C).integrableOn (ae_restrict_of_ae he)

/-- All three value fields of a homogeneous solution on a smooth bounded domain
with positive time horizon are zero in cylinder L². -/
public theorem Homogeneous.zero (hw : Homogeneous D w) (hΩ : IsSmoothBoundedDomain Ω)
    (hT : 0 < T) : w.p = 0 ∧ w.q = 0 ∧ w.r = 0 := by
  have h := zero_energy hw hΩ hT
  rw [w.energy_integral] at h
  exact ⟨norm_eq_zero.mp (by nlinarith), norm_eq_zero.mp (by nlinarith),
    norm_eq_zero.mp (by nlinarith)⟩

/-- With fixed data on a smooth bounded domain over a positive time horizon,
two adjoint field solutions have equal first, middle and third values in L². -/
public theorem Equations.unique {z : Fields Ω T} (hw : Equations D w) (hz : Equations D z)
    (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T) :
    w.p = z.p ∧ w.q = z.q ∧ w.r = z.r := by
  simpa only [Fields.difference, sub_eq_zero] using (hw.difference hz).zero hΩ hT

end

end Domains.Biology.CancerGenomics.ChemotacticAdjoint
