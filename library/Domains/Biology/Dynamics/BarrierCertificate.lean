/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.ODE.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Barrier certificates invalidate biological models

For the model `x' = f(x, p)` with state `x ∈ X ⊆ Fin n → ℝ` and unknown parameters
`p ∈ P ⊆ Fin m → ℝ`, a barrier function `B(x, p, t)` with strictly positive endpoint
difference for every pair of measured states and nonpositive derivative along the dynamics
excludes every admissible constant parameter and integral-curve trajectory on the closed
measurement interval `Set.Icc t₁ tₗ`. The proof composes the trajectory with the jointly
differentiable barrier, splits the joint Fréchet derivative into its spatial Fréchet term
and its time-derivative term, and concludes by antitonicity of the composition on the
interval.

## Main results

* `WantedExt.Biology.BarrierCertificateWanted.model_invalidated_of_barrier`: a barrier
  certificate satisfying the separation and nonpositivity hypotheses invalidates the model.

## References

* Source: J. Anderson and A. Papachristodoulou, "On validation and invalidation of
  biological models", BMC Bioinformatics (2009), Theorem 1.
  https://doi.org/10.1186/1471-2105-10-132
-/

@[expose] public section

namespace WantedExt.Biology.BarrierCertificateWanted

private theorem joint_fderiv_apply (n m : ℕ)
    (B : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (p : Fin m → ℝ) (x : Fin n → ℝ) (t : ℝ)
    (h : DifferentiableAt ℝ (fun y : (Fin n → ℝ) × ℝ => B y.1 p y.2) (x, t))
    (u : Fin n → ℝ) (v : ℝ) :
    fderiv ℝ (fun y : (Fin n → ℝ) × ℝ => B y.1 p y.2) (x, t) (u, v)
      = fderiv ℝ (fun y => B y p t) x u + v * deriv (fun s => B x p s) t := by
  have hcompL : HasFDerivAt
      ((fun y : (Fin n → ℝ) × ℝ => B y.1 p y.2) ∘ (fun y : Fin n → ℝ => (y, t)))
      ((fderiv ℝ (fun y : (Fin n → ℝ) × ℝ => B y.1 p y.2) (x, t)).comp
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) x :=
    h.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
  have hleft : (fderiv ℝ (fun y : (Fin n → ℝ) × ℝ => B y.1 p y.2) (x, t)).comp
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)
      = fderiv ℝ (fun y => B y p t) x :=
    (HasFDerivAt.fderiv hcompL).symm
  have hcompR : HasFDerivAt ((fun y : (Fin n → ℝ) × ℝ => B y.1 p y.2) ∘ (fun s : ℝ => (x, s)))
      ((fderiv ℝ (fun y : (Fin n → ℝ) × ℝ => B y.1 p y.2) (x, t)).comp
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ)) t :=
    h.hasFDerivAt.comp t (hasFDerivAt_prodMk_right x t)
  have hright : deriv (fun s => B x p s) t
      = (fderiv ℝ (fun y : (Fin n → ℝ) × ℝ => B y.1 p y.2) (x, t)).comp
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ) 1 :=
    (hcompR.hasDerivAt).deriv
  have hsmul : (fderiv ℝ (fun y : (Fin n → ℝ) × ℝ => B y.1 p y.2) (x, t)).comp
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ) v
      = v * deriv (fun s => B x p s) t := by
    have h2 : (fderiv ℝ (fun y : (Fin n → ℝ) × ℝ => B y.1 p y.2) (x, t)).comp
          (ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ) (v • (1 : ℝ))
        = v * deriv (fun s => B x p s) t := by
      rw [ContinuousLinearMap.map_smul, smul_eq_mul, hright]
    simpa using h2
  have hdecomp := ContinuousLinearMap.comp_inl_add_comp_inr
    (fderiv ℝ (fun y : (Fin n → ℝ) × ℝ => B y.1 p y.2) (x, t)) (u, v)
  have hfst : (u, v).1 = u := rfl
  have hsnd : (u, v).2 = v := rfl
  rw [hfst, hsnd, hleft, hsmul] at hdecomp
  exact hdecomp.symm

/-- **Barrier certificates invalidate biological models.** For the model `x' = f(x, p)`,
a barrier with strictly positive endpoint difference for every pair of measured states and
nonpositive derivative along the dynamics excludes every admissible constant parameter and
trajectory on the closed measurement interval.

Differentiability in state and time is expressed jointly for `B(·, p, ·)` at each relevant
point, with `p` fixed; no differentiability in `p` or continuity of the derivatives is required.
The spatial Fréchet derivative applied to `f(x, p)` and the time derivative are the two terms
of the joint derivative in direction `(f(x, p), 1)`. Integral curves use derivatives within
the closed interval, including one-sided derivatives at its endpoints.

Source: J. Anderson and A. Papachristodoulou, "On validation and invalidation of biological
models", BMC Bioinformatics (2009), Theorem 1. https://doi.org/10.1186/1471-2105-10-132 -/
public theorem model_invalidated_of_barrier (n m : ℕ)
    (X X₁ Xₗ : Set (Fin n → ℝ)) (P : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (B : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (t₁ tₗ : ℝ) (ht : t₁ < tₗ)
    (hB : ∀ x ∈ X, ∀ p ∈ P, ∀ t ∈ Set.Icc t₁ tₗ,
      DifferentiableAt ℝ (fun y : (Fin n → ℝ) × ℝ => B y.1 p y.2) (x, t))
    (hsep : ∀ x₁ ∈ X₁, ∀ xₗ ∈ Xₗ, ∀ p ∈ P,
      0 < B xₗ p tₗ - B x₁ p t₁)
    (hnonpos : ∀ x ∈ X, ∀ p ∈ P, ∀ t ∈ Set.Icc t₁ tₗ,
      fderiv ℝ (fun y => B y p t) x (f x p) + deriv (fun s => B x p s) t ≤ 0) :
    ¬ ∃ p ∈ P, ∃ γ : ℝ → Fin n → ℝ,
      IsIntegralCurveOn γ (fun _ x => f x p) (Set.Icc t₁ tₗ) ∧
      Set.MapsTo γ (Set.Icc t₁ tₗ) X ∧ γ t₁ ∈ X₁ ∧ γ tₗ ∈ Xₗ := by
  rintro ⟨p, hp, γ, hγ, hmaps, h1, hl⟩
  have hderiv : ∀ t ∈ Set.Icc t₁ tₗ, HasDerivWithinAt (fun t => B (γ t) p t)
      (fderiv ℝ (fun y => B y p t) (γ t) (f (γ t) p)
        + deriv (fun s => B (γ t) p s) t)
      (Set.Icc t₁ tₗ) t := by
    intro t hmem
    have hBt := hB (γ t) (hmaps hmem) p hp t hmem
    have hcurve : HasDerivWithinAt (fun t => (γ t, t)) (f (γ t) p, 1)
        (Set.Icc t₁ tₗ) t :=
      (hγ t hmem).prodMk (hasDerivWithinAt_id t (Set.Icc t₁ tₗ))
    have hcomp : HasDerivWithinAt ((fun y : (Fin n → ℝ) × ℝ => B y.1 p y.2) ∘ (fun t => (γ t, t)))
        ((fderiv ℝ (fun y : (Fin n → ℝ) × ℝ => B y.1 p y.2) (γ t, t)) (f (γ t) p, 1))
        (Set.Icc t₁ tₗ) t :=
      hBt.hasFDerivAt.comp_hasDerivWithinAt (f := fun t => (γ t, t)) t hcurve
    have hcomp' : HasDerivWithinAt (fun t => B (γ t) p t)
        (fderiv ℝ (fun y : (Fin n → ℝ) × ℝ => B y.1 p y.2) (γ t, t) (f (γ t) p, 1))
        (Set.Icc t₁ tₗ) t := hcomp
    have hval := joint_fderiv_apply n m B p (γ t) t hBt (f (γ t) p) 1
    rw [hval] at hcomp'
    simpa using hcomp'
  have hnonpos' : ∀ t ∈ Set.Icc t₁ tₗ,
      fderiv ℝ (fun y => B y p t) (γ t) (f (γ t) p)
        + deriv (fun s => B (γ t) p s) t ≤ 0 :=
    fun t hmem => hnonpos (γ t) (hmaps hmem) p hp t hmem
  have hcont : ContinuousOn (fun t => B (γ t) p t) (Set.Icc t₁ tₗ) :=
    fun t hmem => (hderiv t hmem).continuousWithinAt
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ tₗ) hcont
    (fun t hmem => (hderiv t (interior_subset hmem)).mono interior_subset)
    (fun t hmem => hnonpos' t (interior_subset hmem))
  have hle : B (γ tₗ) p tₗ ≤ B (γ t₁) p t₁ :=
    hanti (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht.le
  have hsep' := hsep (γ t₁) h1 (γ tₗ) hl p hp
  linarith

end WantedExt.Biology.BarrierCertificateWanted
