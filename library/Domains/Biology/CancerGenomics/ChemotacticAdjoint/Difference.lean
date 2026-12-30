/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticAdjoint.SliceEquations
import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Representatives

/-!
# Homogeneous equations for the adjoint difference

Move both outer rates to the time derivative of the middle equation.
Subtracting two solutions cancels the distributed source and terminal
datum. The three resulting equations have forces depending only on the
values of the three fields.
-/

open Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann

namespace Domains.Biology.CancerGenomics.ChemotacticAdjoint

noncomputable section

variable {Ω : Set (E 3)} {T : ℝ} {D : Data Ω T} {w z : Fields Ω T}

/-- Componentwise difference of two tuples of adjoint fields. -/
@[expose] public def Fields.difference (w z : Fields Ω T) : Fields Ω T :=
  ⟨w.p - z.p, w.q - z.q, w.r - z.r, w.dp - z.dp, w.dq - z.dq, w.dr - z.dr,
    w.vp - z.vp, w.vr - z.vr⟩

/-- Time-tested combination in the middle difference equation after moving
both outer rates to the left. -/
@[expose] public def Data.combination (D : Data Ω T) (w : Fields Ω T) :=
  w.q + D.b • w.p + (D.b * D.χ) • w.r

/-- Middle force on a difference of fields, scaled by the reciprocal time
coefficient and with both outer rates moved to the left. -/
@[expose] public def Data.reaction (D : Data Ω T) (w : Fields Ω T) :=
  D.b • (D.χ • D.forceR w.p w.q w.r - D.B.act w.q - D.H.act w.p - D.J.act (w.p - w.r))

/-- Spatial gradient and homogeneous terminal equations for the three values.
Only gradient slots and values occur after the outer rates cancel. -/
public structure Homogeneous (D : Data Ω T) (w : Fields Ω T) : Prop where
  /-- Weak first gradient. -/
  dp : WeakGrad w.p w.dp
  /-- Weak middle gradient. -/
  dq : WeakGrad w.q w.dq
  /-- Weak third gradient. -/
  dr : WeakGrad w.r w.dr
  /-- First homogeneous terminal equation. -/
  p : ZeroTerminal w.p D.a w.dp (D.a • D.forceP w.p w.q w.r)
  /-- Middle homogeneous terminal equation with coupled time test. -/
  q : ZeroTerminal (D.combination w) D.b w.dq (D.reaction w)
  /-- Third homogeneous terminal equation. -/
  r : ZeroTerminal w.r 1 w.dr (D.forceR w.p w.q w.r)

private theorem grad_sub {g d : Fin 3 → SpaceTimeL2 Ω T} {S : Set (E 3 × ℝ)}
    {ψ : E 3 × ℝ → ℝ} (h : IsSpaceTimeTestFunction S ψ) :
    gradPair (g - d) h = gradPair g h - gradPair d h := by
  simp only [gradPair, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib]

private theorem weak_sub {u v : SpaceTimeL2 Ω T} {g d : Fin 3 → SpaceTimeL2 Ω T}
    (hu : WeakGrad u g) (hv : WeakGrad v d) : WeakGrad (u - v) (g - d) := by
  intro ψ h j
  rw [inner_sub_left, Pi.sub_apply, inner_sub_left, hu ψ h, hv ψ h, neg_sub']

/-- The componentwise difference of any two field solutions with the same data
has zero terminal data and no additive source. -/
public theorem Equations.difference (hw : Equations D w) (hz : Equations D z) :
    Homogeneous D (w.difference z) := by
  refine ⟨weak_sub hw.dp hz.dp, weak_sub hw.dq hz.dq, weak_sub hw.dr hz.dr, ?_, ?_, ?_⟩
  · intro ψ h
    have h₁ := hw.p.restrict h
    have h₂ := hz.p.restrict h
    simp only [Fields.difference, grad_sub, Data.forceP, real_inner_smul_left,
      inner_sub_left, Multiplier.inner_act, hw.vp ψ h, hz.vp ψ h] at h₁ h₂ ⊢
    linarith
  · intro ψ h
    have h₁ := hw.q ψ h
    have h₂ := hz.q ψ h
    simp only [Data.forceQ, Data.combination, Data.reaction, Data.forceR, Fields.difference,
      grad_sub, inner_add_left, inner_sub_left, real_inner_smul_left, Multiplier.inner_act,
      hw.vp ψ h, hz.vp ψ h, hw.vr ψ h, hz.vr ψ h] at h₁ h₂ ⊢
    linarith
  intro ψ h
  have h₁ := hw.r.restrict h
  have h₂ := hz.r.restrict h
  simp only [Fields.difference, grad_sub, Data.forceR, inner_add_left, real_inner_smul_left,
    inner_sub_left, Multiplier.inner_act, hw.vr ψ h, hz.vr ψ h] at h₁ h₂ ⊢
  linarith

end

end Domains.Biology.CancerGenomics.ChemotacticAdjoint
