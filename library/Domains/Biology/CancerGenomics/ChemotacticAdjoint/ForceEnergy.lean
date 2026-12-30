/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Difference
public import MathlibExt.Analysis.PDE.NeumannFinalIntervals
public import MathlibExt.Analysis.PDE.NeumannSliceActions

/-!
# Estimate integrated adjoint forces

Each homogeneous force is obtained from the values by linear combinations
and bounded multipliers. Bound its squared later integral by a multiple
of the total remaining energy.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann

namespace Domains.Biology.CancerGenomics.ChemotacticAdjoint

noncomputable section

variable {Ω : Set (E 3)} {T : ℝ} {D : Data Ω T} {w : Fields Ω T}
local notation "I" => Ioo (0 : ℝ) T
local notation "μ" => Measure.restrict volume I

/-- Sum of the three squared spatial norms at one time. -/
@[expose] public def Fields.energy (w : Fields Ω T) (t : ℝ) :=
  ‖slice w.p t‖ ^ 2 + ‖slice w.q t‖ ^ 2 + ‖slice w.r t‖ ^ 2

/-- Slice energy is nonnegative at every time. -/
public theorem Fields.energy_nonneg (w : Fields Ω T) (t : ℝ) : 0 ≤ w.energy t := by
  unfold energy
  positivity

private theorem square (u : SpaceTimeL2 Ω T) :
    Integrable (fun t => ‖slice u t‖ ^ 2) μ ∧ (∫ t in I, ‖slice u t‖ ^ 2) = ‖u‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using
    And.intro (inner_slices u u).1 (inner_slices u u).2.symm

/-- The slice energy is integrable by the cylinder inner product formula. -/
public theorem Fields.energy_integrable (w : Fields Ω T) : Integrable w.energy μ :=
  (((square w.p).1).add (square w.q).1).add (square w.r).1

/-- The integrated energy is the sum of squared cylinder norms. -/
public theorem Fields.energy_integral (w : Fields Ω T) :
    (∫ t in I, w.energy t) = ‖w.p‖ ^ 2 + ‖w.q‖ ^ 2 + ‖w.r‖ ^ 2 := by
  unfold energy
  have hi : Integrable (fun t => ‖slice w.p t‖ ^ 2 + ‖slice w.q t‖ ^ 2) μ :=
    (square w.p).1.add (square w.q).1
  rw [integral_add hi (square w.r).1,
    integral_add (square w.p).1 (square w.q).1, (square w.p).2, (square w.q).2, (square w.r).2]

private def Controlled (w : Fields Ω T) (f : SpaceTimeL2 Ω T) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂μ, ‖slice f t‖ ≤ C * Real.sqrt (w.energy t)

namespace Controlled

variable {u v : SpaceTimeL2 Ω T}

private theorem value (h : ∀ t, ‖slice u t‖ ^ 2 ≤ w.energy t) : Controlled w u :=
  ⟨1, zero_le_one, .of_forall fun t => by rw [one_mul]; exact Real.le_sqrt_of_sq_le (h t)⟩

private theorem sub (hu : Controlled w u) (hv : Controlled w v) : Controlled w (u - v) := by
  obtain ⟨A, ha, hu⟩ := hu
  obtain ⟨B, hb, hv⟩ := hv
  refine ⟨A + B, add_nonneg ha hb, ?_⟩
  filter_upwards [hu, hv, slice_sub u v] with t h₁ h₂ he
  rw [he, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

private theorem add (hu : Controlled w u) (hv : Controlled w v) : Controlled w (u + v) := by
  obtain ⟨A, ha, hu⟩ := hu
  obtain ⟨B, hb, hv⟩ := hv
  refine ⟨A + B, add_nonneg ha hb, ?_⟩
  filter_upwards [hu, hv, slice_add u v] with t h₁ h₂ he
  rw [he, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

private theorem smul (c : ℝ) (hu : Controlled w u) : Controlled w (c • u) := by
  obtain ⟨A, ha, hu⟩ := hu
  refine ⟨‖c‖ * A, by positivity, ?_⟩
  filter_upwards [hu, slice_smul c u] with t ht he
  rw [he, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

private theorem act (B : Multiplier Ω T) (hu : Controlled w u) : Controlled w (B.act u) := by
  obtain ⟨A, ha, hu⟩ := hu
  have hb : 0 ≤ B.bound := lpNorm_nonneg
  refine ⟨B.bound * A, mul_nonneg hb ha, ?_⟩
  filter_upwards [hu, B.norm_slice u] with t ht he
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left ht hb)

private theorem force (hu : Controlled w u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖later μ (slice u) t‖ ^ 2 ≤ C * later μ w.energy t := by
  obtain ⟨A, _, hA⟩ := hu
  refine ⟨Measure.real μ univ * A ^ 2, by positivity, fun t => ?_⟩
  have he : ∀ᵐ s ∂μ, ‖slice u s‖ ^ 2 ≤ A ^ 2 * w.energy s := by
    filter_upwards [hA] with s hs
    simpa only [mul_pow, Real.sq_sqrt (w.energy_nonneg s)] using
      pow_le_pow_left₀ (norm_nonneg _) hs 2
  refine (later_norm_sq (slice_memLp u) t).trans ?_
  rw [mul_assoc, later, later, ← integral_const_mul (A ^ 2)]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae (square u).1.integrableOn
    (w.energy_integrable.const_mul _).integrableOn (ae_restrict_of_ae he)) measureReal_nonneg

end Controlled

/-- The squared norms of the later integrals of the three homogeneous forces
are each bounded by a constant times the energy on that final interval. -/
public theorem Data.force_energy (D : Data Ω T) (w : Fields Ω T) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      (∀ t, ‖later μ (slice (D.a • D.forceP w.p w.q w.r)) t‖ ^ 2 ≤ A * later μ w.energy t) ∧
      (∀ t, ‖later μ (slice (D.reaction w)) t‖ ^ 2 ≤ B * later μ w.energy t) ∧
      (∀ t, ‖later μ (slice (D.forceR w.p w.q w.r)) t‖ ^ 2 ≤ C * later μ w.energy t) := by
  have hp : Controlled w w.p := .value (by intro t; unfold Fields.energy; nlinarith)
  have hq : Controlled w w.q := .value (by intro t; unfold Fields.energy; nlinarith)
  have hr : Controlled w w.r := .value (by intro t; unfold Fields.energy; nlinarith)
  have h := (hp.sub hr).act D.A
  have hx : Controlled w (D.forceR w.p w.q w.r) := (hq.smul D.χ).add h
  obtain ⟨A, ha, hA⟩ := ((hq.sub h).smul D.a).force
  obtain ⟨B, hb, hB⟩ := (((((hx.smul D.χ).sub (hq.act D.B)).sub (hp.act D.H)).sub
    ((hp.sub hr).act D.J)).smul D.b).force
  obtain ⟨C, hc, hC⟩ := hx.force
  exact ⟨A, B, C, ha, hb, hc, hA, hB, hC⟩

end

end Domains.Biology.CancerGenomics.ChemotacticAdjoint
