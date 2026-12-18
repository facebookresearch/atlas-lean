/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CahnHilliardDarcyControl
public import DomainsTest.Biology.CancerGenomics.CahnHilliardDarcy
import Mathlib.Tactic.NormNum

/-!
Tests for the Cahn–Hilliard–Darcy control problem on the unit-disc model of the model tests:
positivity of the mass budget, membership of the zero control in `𝒰_ad` and `𝒰̃` (so `𝒰_ad` is
nonempty), the mean constraint it implies, the remaining hypotheses of the control problem in
`WantedExt.Biology.CancerGenomics.CahnHilliardDarcyControlWanted.optimalDistributedControl`, the
variational inequality for the zero adjoint state, and the critical cone.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.CahnHilliardDarcyControl

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev
open Domains.Biology.CancerGenomics.CahnHilliardDarcy
open Domains.Biology.CancerGenomics.CahnHilliardDarcyControl
open DomainsTest.Biology.CancerGenomics.CahnHilliardDarcy

/-- The constant bounds `R_min = -1`, `R_max = 1`. -/
def Rlo : ℝ → E 2 → ℝ := fun _ _ => -1

/-- The constant upper bound `R_max = 1`. -/
def Rhi : ℝ → E 2 → ℝ := fun _ _ => 1

theorem massBudget_pos : 0 < massBudget M₀ 0 (1 / 4) := by
  have h := ENNReal.toReal_pos M₀.Ω.volume_carrier_pos.ne' M₀.Ω.volume_carrier_lt_top.ne
  have h0 : spatialMean M₀.Ω.carrier 0 = 0 := by simp [spatialMean]
  rw [massBudget, h0]
  norm_num
  exact h

theorem uncurry_zero : Function.uncurry (0 : ℝ → E 2 → ℝ) = 0 := rfl

theorem zero_mem_admissible :
    (0 : ℝ → E 2 → ℝ) ∈ admissibleControls M₀ 0 1 (1 / 4) Rlo Rhi := by
  refine ⟨⟨memLqSobolev_zero _ _ _ _ _, by simp [dualTimeDerivNorm_zero]⟩, ?_, ?_, ?_,
    ae_of_all _ fun q => by norm_num [Rlo, Rhi]⟩
  · rw [uncurry_zero]
    exact MemLp.zero
  · simp [controlNorm, l2H1Norm_zero, dualTimeDerivNorm_zero]
  · rw [uncurry_zero, eLpNorm_zero]
    exact zero_le

example : (admissibleControls M₀ 0 1 (1 / 4) Rlo Rhi).Nonempty := ⟨0, zero_mem_admissible⟩

example : (0 : ℝ → E 2 → ℝ) ∈ enlargedControls M₀ 0 1 (1 / 4) :=
  admissibleControls_subset_enlargedControls M₀ one_pos (by norm_num) massBudget_pos.le
    zero_mem_admissible

example : M₀.MeanConstraint 0 0 (2 * (1 / 4)) :=
  meanConstraint_of_mem_admissible M₀ massBudget_pos.le zero_mem_admissible

example : M₀.MeanConstraint 0 0 (1 / 4) :=
  meanConstraint_of_mem_enlarged M₀
    (admissibleControls_subset_enlargedControls M₀ one_pos (by norm_num) massBudget_pos.le
      zero_mem_admissible)

/-- The remaining hypotheses of the control problem hold for `φ_Ω = 0`, `φ_Q = 0`, `α₁ = 0`,
`α₂ = β = 1`, `r₁ = 1`, `δ₀ = 1/4 < (1 - |φ̄₀|)/2` and the bounds `-1 ≤ R ≤ 1`. -/
example : MemSobolevOn 1 2 M₀.Ω.carrier 0 ∧
    MemLp (Function.uncurry (0 : ℝ → E 2 → ℝ)) 2 (volume.restrict M₀.Q) ∧
    (1 / 4 : ℝ) < (1 - |spatialMean M₀.Ω.carrier 0|) / 2 ∧
    MemLp (Function.uncurry Rlo) ⊤ (volume.restrict M₀.Q) ∧
    MemLp (Function.uncurry Rhi) ⊤ (volume.restrict M₀.Q) ∧
    (∀ᵐ q ∂volume.restrict M₀.Q, Rlo q.1 q.2 ≤ Rhi q.1 q.2) := by
  refine ⟨memSobolevOn_zero 1 2 _, by rw [uncurry_zero]; exact MemLp.zero, ?_,
    memLp_top_const _, memLp_top_const _, ae_of_all _ fun q => by norm_num [Rlo, Rhi]⟩
  simp [spatialMean]
  norm_num

/-- The zero control with its zero state and zero adjoint state satisfies the variational
inequality `∫_Q (ρ* + β R*)(R - R*) ≥ 0` (here with equality), for `α₁ = 0` and `φ_Q = 0`. -/
example (β : ℝ) (R : ℝ → E 2 → ℝ) :
    0 ≤ ∫ q in M₀.Q, (zeroAdjoint.ρ q.1 q.2 + β * (0 : ℝ → E 2 → ℝ) q.1 q.2) *
      (R q.1 q.2 - (0 : ℝ → E 2 → ℝ) q.1 q.2) := by
  simp [zeroAdjoint]

example : 0 ≤ cost M₀ 1 1 1 0 0 0 0 := cost_nonneg M₀ zero_le_one zero_le_one zero_le_one _ _ _ _

/-- The zero direction lies in the critical cone of the zero control with zero costate, but it is
excluded from the second-order condition, which only constrains directions that are not zero
almost everywhere in `Q`. -/
example : (0 : ℝ → E 2 → ℝ) ∈ criticalCone M₀ 1 Rlo Rhi 0 0 ∧
    Function.uncurry (0 : ℝ → E 2 → ℝ) =ᵐ[volume.restrict M₀.Q] 0 := by
  refine ⟨⟨⟨memLqSobolev_zero _ _ _ _ _, by simp [dualTimeDerivNorm_zero]⟩, ?_,
    ae_of_all _ fun q => by simp [Rlo, Rhi]⟩, by rw [uncurry_zero]⟩
  rw [uncurry_zero]
  exact MemLp.zero

end DomainsTest.Biology.CancerGenomics.CahnHilliardDarcyControl
