/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Coefficients

/-!
# The weak middle equation for the tumour adjoint

The first backward derivative accounts for the time test on the first variable.
The third elliptic identity turns the difference of its force and rate into a
gradient pairing. These substitutions recover the coupled integral equation
including the terminal tracking term.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

namespace Domains.Biology.CancerGenomics.ChemotacticAdjoint

noncomputable section

variable {M : Model} {c : CostData} {ū : Control} {μb φb σb : SpaceTime → ℝ}
  {D : Data M.Ω M.T} {w : Fields M.Ω M.T} {p q r : SpaceTime → ℝ}

local notation "ν" => Measure.prod (Measure.restrict volume M.Ω)
  (Measure.restrict volume (Ioo 0 M.T))

private theorem lower_terms (hd : Matches M c ū μb φb σb D)
    (hp : ⇑w.p =ᵐ[ν] p) (hq : ⇑w.q =ᵐ[ν] q) (hr : ⇑w.r =ᵐ[ν] r) :
    ⇑(D.B.act w.q + D.H.act w.p + D.J.act (w.p - w.r)) =ᵐ[ν] fun z =>
      iteratedDeriv 2 M.F (φb z) * q z + deriv M.h (φb z) * ū.1 z * p z -
        deriv M.P (φb z) * M.coupling (μb z) (φb z) (σb z) * (p z - r z) +
        M.χ * M.P (φb z) * (p z - r z) := by
  filter_upwards [hp, hq, hr, Lp.coeFn_add (D.B.act w.q + D.H.act w.p)
    (D.J.act (w.p - w.r)), Lp.coeFn_add (D.B.act w.q) (D.H.act w.p),
    D.B.act_ae w.q, D.H.act_ae w.p, D.J.act_ae (w.p - w.r), Lp.coeFn_sub w.p w.r]
    with z hp hq hr h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₁, Pi.add_apply, h₂, h₃, h₄, h₅, h₆, Pi.sub_apply, hp, hq, hr, hd.B, hd.H, hd.J]
  ring

private theorem weighted {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {y v : Lp ℝ 2 μ} {a : ℝ} {f g : X → ℝ} (hy : ⇑y =ᵐ[μ] fun z => a * f z)
    (hv : ⇑v =ᵐ[μ] g) : ⟪y, v⟫ = a * ∫ z, f z * g z ∂μ := by
  rw [pairing hy hv, ← integral_const_mul]
  simp only [mul_assoc]

/-- For matching model coefficients and representatives, the middle heat equation
is equivalent to the coupled integral equation, assuming the first backward rate
identity and the third elliptic identity. -/
public theorem Matches.middle (hd : Matches M c ū μb φb σb D)
    {Dq Dr : Fin 3 → SpaceTime → ℝ} (hp : ⇑w.p =ᵐ[ν] p) (hq : ⇑w.q =ᵐ[ν] q)
    (hr : ⇑w.r =ᵐ[ν] r) (hdq : ∀ j, ⇑(w.dq j) =ᵐ[ν] Dq j)
    (hdr : ∀ j, ⇑(w.dr j) =ᵐ[ν] Dr j) (hvp : Backward w.p w.vp)
    (he : Elliptic 1 w.vr w.dr (D.forceR w.p w.q w.r)) :
    Heat D.b w.q w.dq (D.forceQ w.p w.q w.r w.vp w.vr) D.terminal ↔
      ∀ ψ : SpaceTime → ℝ, IsSpaceTimeTestFunction (univ ×ˢ Ioi 0) ψ →
        (∫ z in M.Q, (p z + M.β * q z) * fderiv ℝ ψ z (0, 1)) +
            (∫ z in M.Q, ∑ i, Dq i z * fderiv ℝ ψ z (EuclideanSpace.single i 1, 0)) -
            M.χ * (∫ z in M.Q, ∑ i, Dr i z * fderiv ℝ ψ z (EuclideanSpace.single i 1, 0)) +
            (∫ z in M.Q, (iteratedDeriv 2 M.F (φb z) * q z + deriv M.h (φb z) * ū.1 z * p z -
              deriv M.P (φb z) * M.coupling (μb z) (φb z) (σb z) * (p z - r z) +
              M.χ * M.P (φb z) * (p z - r z)) * ψ z) =
          c.b₁ * (∫ z in M.Q, (φb z - c.targetQ z) * ψ z) +
            c.b₂ * ∫ x in M.Ω, (φb (x, M.T) - c.targetΩ x) * ψ (x, M.T) := by
  apply forall_congr'
  intro ψ
  apply forall_congr'
  intro h
  have hb := D.hb
  rw [hd.b, inv_pos] at hb
  have hs := hd.source
  rw [Model.Q, cylinder_volume] at hs
  have ht : ⇑(w.p + M.β • w.q) =ᵐ[ν] fun z => p z + M.β * q z := by
    filter_upwards [Lp.coeFn_add w.p (M.β • w.q), Lp.coeFn_smul M.β w.q, hp, hq]
      with z h₁ h₂ h₃ h₄
    simp only [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃, h₄]
  have hz := weighted hd.terminal (test_ae M.Ω (section_test h M.T))
  simp only [mul_assoc, integral_const_mul] at hz
  have hj := joint_ae M.Ω M.T h
  have hx := he.restrict h
  rw [one_mul, one_mul] at hx
  rw [Model.Q, ← gradPair_eq hdq h, ← gradPair_eq hdr h, cylinder_volume,
    ← pairing ht (jointD_ae _ _ h _), ← pairing (lower_terms hd hp hq hr) hj,
    ← weighted hs hj, hz, Data.forceQ, hd.b, hd.chi]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hvp ψ h, ← hx]
  field_simp
  constructor <;> intro H <;> linarith

end

end Domains.Biology.CancerGenomics.ChemotacticAdjoint
