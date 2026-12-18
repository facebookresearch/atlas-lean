/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.BarrierCertificate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Tests for barrier certificates invalidating biological models

A one-dimensional model with constant unit velocity on `Set.univ`, measured at times `0`
and `1` in the sets `X₁ = {x | x 0 = 0}` and `Xₗ = {x | x 0 = 2}`: the linear barrier
`Bbar(x, p, t) = x 0 - t` has endpoint difference `1` and zero derivative along the
dynamics, so the model is invalidated. The examples apply
`WantedExt.Biology.BarrierCertificateWanted.model_invalidated_of_barrier` to this instance,
show the ramp trajectory from the initial set cannot reach the final set, and show the
ramp trajectory reaching the final set cannot have started in the initial set.

## Main results

* `DomainsTest.Biology.Dynamics.BarrierCertificate.X₁`,
  `DomainsTest.Biology.Dynamics.BarrierCertificate.Xₗ`,
  `DomainsTest.Biology.Dynamics.BarrierCertificate.fconst`,
  `DomainsTest.Biology.Dynamics.BarrierCertificate.Bbar`,
  `DomainsTest.Biology.Dynamics.BarrierCertificate.p₀` and
  `DomainsTest.Biology.Dynamics.BarrierCertificate.proj0`: the concrete instance.
* Three examples applying the invalidation theorem to it.

## References

* Source: J. Anderson and A. Papachristodoulou, "On validation and invalidation of
  biological models", BMC Bioinformatics (2009), Theorem 1.
  https://doi.org/10.1186/1471-2105-10-132
-/

namespace DomainsTest.Biology.Dynamics.BarrierCertificate

open WantedExt.Biology.BarrierCertificateWanted

private def X₁ : Set (Fin 1 → ℝ) := {x | x 0 = 0}

private def Xₗ : Set (Fin 1 → ℝ) := {x | x 0 = 2}

private def fconst : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ => 1

private def Bbar : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ := fun x _ t => x 0 - t

private def p₀ : Fin 1 → ℝ := fun _ => 0

private def proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0

private theorem hB_inst : ∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)), ∀ p ∈ (Set.univ : Set (Fin 1 → ℝ)),
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
    DifferentiableAt ℝ (fun y : (Fin 1 → ℝ) × ℝ => Bbar y.1 p y.2) (x, t) := by
  intro x _ p _ t _
  have h1 : DifferentiableAt ℝ (⇑proj0 ∘ Prod.fst) (x, t) :=
    proj0.differentiableAt.comp (x, t) differentiableAt_fst
  have h2 : DifferentiableAt ℝ (fun y : (Fin 1 → ℝ) × ℝ => y.2) (x, t) :=
    differentiableAt_snd
  exact h1.sub h2

private theorem hsep_inst : ∀ x₁ ∈ X₁, ∀ xₗ ∈ Xₗ, ∀ p ∈ (Set.univ : Set (Fin 1 → ℝ)),
    0 < Bbar xₗ p 1 - Bbar x₁ p 0 := by
  intro x₁ hx₁ xₗ hxₗ p _
  have e1 : x₁ 0 = 0 := hx₁
  have e2 : xₗ 0 = 2 := hxₗ
  change (0 : ℝ) < (xₗ 0 - 1) - (x₁ 0 - 0)
  rw [e1, e2]
  norm_num

private theorem hnonpos_inst : ∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)),
    ∀ p ∈ (Set.univ : Set (Fin 1 → ℝ)),
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
    fderiv ℝ (fun y => Bbar y p t) x (fconst x p) + deriv (fun s => Bbar x p s) t ≤ 0 := by
  intro x _ p _ t _
  have hpart : fderiv ℝ (fun y : Fin 1 → ℝ => Bbar y p t) x (fconst x p) = 1 := by
    have hF : HasFDerivAt (⇑proj0 - fun _ => t) (proj0 - 0) x :=
      proj0.hasFDerivAt.sub (hasFDerivAt_const t x)
    have hfd := HasFDerivAt.fderiv hF
    have hap : fderiv ℝ (⇑proj0 - fun _ => t) x (fun _ => (1 : ℝ)) = 1 := by
      rw [hfd]
      simp [proj0]
    exact hap
  have htime : deriv (fun s : ℝ => Bbar x p s) t = -1 := by
    have hD : HasDerivAt (fun s : ℝ => x 0 - s) (0 - 1) t :=
      (hasDerivAt_const t (x 0)).sub (hasDerivAt_id t)
    calc deriv (fun s : ℝ => Bbar x p s) t = deriv (fun s : ℝ => x 0 - s) t := rfl
      _ = 0 - 1 := hD.deriv
      _ = -1 := by norm_num
  rw [hpart, htime]
  norm_num

private theorem ramp_is_curve : IsIntegralCurveOn (fun t : ℝ => fun _ : Fin 1 => t)
    (fun _ x => fconst x p₀) (Set.Icc 0 1) := by
  intro t _
  have hL : HasFDerivAt (⇑(ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ))
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ) t :=
    (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ).hasFDerivAt
  have hline : HasDerivWithinAt (fun t : ℝ => fun _ : Fin 1 => t) (fun _ => (1 : ℝ))
      (Set.Icc 0 1) t :=
    hL.comp_hasDerivWithinAt (f := id) t (hasDerivWithinAt_id t (Set.Icc 0 1))
  exact hline

private theorem shift_is_curve : IsIntegralCurveOn (fun t : ℝ => fun _ : Fin 1 => t + 1)
    (fun _ x => fconst x p₀) (Set.Icc 0 1) := by
  intro t _
  have hL : HasFDerivAt (⇑(ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ))
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ) (t + 1) :=
    (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ).hasFDerivAt
  have hadd0 : HasDerivWithinAt (fun t : ℝ => t + 1) (1 + 0) (Set.Icc 0 1) t :=
    ((hasDerivAt_id t).add (hasDerivAt_const t 1)).hasDerivWithinAt
  have hadd : HasDerivWithinAt (fun t : ℝ => t + 1) 1 (Set.Icc 0 1) t := by
    simpa using hadd0
  have hline : HasDerivWithinAt (fun t : ℝ => fun _ : Fin 1 => t + 1) (fun _ => (1 : ℝ))
      (Set.Icc 0 1) t :=
    hL.comp_hasDerivWithinAt (f := fun t : ℝ => t + 1) t hadd
  exact hline

example : ¬ ∃ γ : ℝ → Fin 1 → ℝ,
    IsIntegralCurveOn γ (fun _ x => fconst x p₀) (Set.Icc 0 1) ∧
    Set.MapsTo γ (Set.Icc 0 1) Set.univ ∧ γ 0 ∈ X₁ ∧ γ 1 ∈ Xₗ := by
  intro hex
  exact model_invalidated_of_barrier 1 1 Set.univ X₁ Xₗ Set.univ fconst Bbar 0 1
    (by norm_num) hB_inst hsep_inst hnonpos_inst ⟨p₀, Set.mem_univ _, hex⟩

example : (fun t : ℝ => fun _ : Fin 1 => t) 1 ∉ Xₗ := by
  intro hcon
  have hstart : ((fun t : ℝ => fun _ : Fin 1 => t) 0) 0 = 0 := rfl
  have hmaps : Set.MapsTo (fun t : ℝ => fun _ : Fin 1 => t) (Set.Icc 0 1) Set.univ :=
    fun t _ => Set.mem_univ _
  exact model_invalidated_of_barrier 1 1 Set.univ X₁ Xₗ Set.univ fconst Bbar 0 1
    (by norm_num) hB_inst hsep_inst hnonpos_inst
    ⟨p₀, Set.mem_univ _, (fun t : ℝ => fun _ : Fin 1 => t), ramp_is_curve, hmaps, hstart, hcon⟩

example : (fun t : ℝ => fun _ : Fin 1 => t + 1) 0 ∉ X₁ := by
  intro hcon
  have hend : ((fun t : ℝ => fun _ : Fin 1 => t + 1) 1) 0 = 2 := by norm_num
  have hmaps : Set.MapsTo (fun t : ℝ => fun _ : Fin 1 => t + 1) (Set.Icc 0 1) Set.univ :=
    fun t _ => Set.mem_univ _
  exact model_invalidated_of_barrier 1 1 Set.univ X₁ Xₗ Set.univ fconst Bbar 0 1
    (by norm_num) hB_inst hsep_inst hnonpos_inst
    ⟨p₀, Set.mem_univ _, (fun t : ℝ => fun _ : Fin 1 => t + 1), shift_is_curve, hmaps, hcon, hend⟩

end DomainsTest.Biology.Dynamics.BarrierCertificate
