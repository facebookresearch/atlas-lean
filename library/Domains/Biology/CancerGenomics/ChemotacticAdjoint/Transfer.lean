/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Middle

/-!
# Passage between adjoint fields and tumour solutions

Under the model assumptions with matching coefficients, a simultaneous limit
along a nontrivial filter supplies all the integrability bounds required for
a solution. Conversely, every adjoint solution gives L² fields satisfying
the same variational equations, without reference to any approximating grid.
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

private theorem laplacians (hd : Matches M c ū μb φb σb D)
    {pt rt lp lr : SpaceTime → ℝ} (hp : ⇑w.p =ᵐ[ν] p) (hq : ⇑w.q =ᵐ[ν] q)
    (hr : ⇑w.r =ᵐ[ν] r) (htp : ⇑(-w.vp) =ᵐ[ν] pt) (htr : ⇑(-w.vr) =ᵐ[ν] rt) :
    (⇑(M.α • w.vp - D.forceP w.p w.q w.r) =ᵐ[ν] lp ∧
      ⇑((1 : ℝ) • w.vr - D.forceR w.p w.q w.r) =ᵐ[ν] lr) ↔
    ∀ᵐ z ∂volume.restrict M.Q,
      -M.α * pt z - lp z - q z + M.P (φb z) * (p z - r z) = 0 ∧
      -rt z - lr z - M.χ * q z - M.P (φb z) * (p z - r z) = 0 := by
  rw [Model.Q, cylinder_volume, Filter.EventuallyEq, Filter.EventuallyEq, ← eventually_and]
  apply eventually_congr
  unfold Data.forceP Data.forceR
  filter_upwards [hp, hq, hr, htp, htr, Lp.coeFn_neg w.vp, Lp.coeFn_neg w.vr,
    Lp.coeFn_sub (M.α • w.vp) (w.q - D.A.act (w.p - w.r)),
    Lp.coeFn_sub ((1 : ℝ) • w.vr) (D.χ • w.q + D.A.act (w.p - w.r)),
    Lp.coeFn_smul M.α w.vp, Lp.coeFn_smul (1 : ℝ) w.vr, Lp.coeFn_smul D.χ w.q,
    Lp.coeFn_sub w.q (D.A.act (w.p - w.r)), Lp.coeFn_add (D.χ • w.q) (D.A.act (w.p - w.r)),
    D.A.act_ae (w.p - w.r), Lp.coeFn_sub w.p w.r]
    with z hp hq hr ht hs hm hn h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  simp only [h₁, h₂, Pi.sub_apply, h₃, h₄, h₆, h₇, Pi.add_apply, h₅, Pi.smul_apply,
    smul_eq_mul, h₈, h₉, hp, hq, hr, ← ht, ← hs, hm, hn, Pi.neg_apply, hd.A]
  rw [hd.chi]
  exact and_congr (by constructor <;> intro h <;> linarith)
    (by constructor <;> intro h <;> linarith)

/-- If the coefficients match along the state and the model satisfies its
assumptions, every simultaneous limit along a nontrivial filter supplies an
adjoint solution represented by the three L² values. -/
public theorem Matches.solution (hd : Matches M c ū μb φb σb D) (hM : M.Assumptions)
    {L : Filter ℕ} [L.NeBot] {R : ℕ → Run D} (hw : Limits L R w) :
    M.IsAdjointSolution c ū μb φb σb w.p w.q w.r := by
  have he := hw.equations hM.domain.isBounded
  have hb := hw.outer_bound hM.domain hM.T_pos
  have hb' : MemLp (⇑w.p) ⊤ (volume.restrict M.Q) ∧ MemLp (⇑w.r) ⊤ (volume.restrict M.Q) := by
    rw [Model.Q, cylinder_volume]
    exact hb
  have ha := he.p
  rw [hd.a] at ha
  refine ⟨⟨⇑(-w.vp), ⇑(-w.vr), ⇑(M.α • w.vp - D.forceP w.p w.q w.r),
    ⇑((1 : ℝ) • w.vr - D.forceR w.p w.q w.r), fun i => ⇑(w.dp i), fun i => ⇑(w.dq i),
    fun i => ⇑(w.dr i), (backward_iff (u := w.p) (v := w.vp) .rfl .rfl).mp he.vp,
    (backward_iff (u := w.r) (v := w.vr) .rfl .rfl).mp he.vr,
    (elliptic_iff (u := w.p) (g := w.dp) (v := w.vp) (F := D.forceP w.p w.q w.r)
      hM.α_pos .rfl (fun _ => .rfl) .rfl).mp ⟨he.dp, ha⟩,
    (elliptic_iff (u := w.r) (g := w.dr) (v := w.vr) (F := D.forceR w.p w.q w.r)
      one_pos .rfl (fun _ => .rfl) .rfl).mp ⟨he.dr, by simpa using he.r⟩,
    (weakGrad_iff (u := w.q) (g := w.dq) .rfl (fun _ => .rfl)).mp he.dq,
    (hd.middle (w := w) .rfl .rfl .rfl (fun _ => .rfl) (fun _ => .rfl) he.vp he.r).mp he.q,
    (laplacians (w := w) hd .rfl .rfl .rfl .rfl .rfl).mp ⟨.rfl, .rfl⟩⟩,
    hb'.1, hb'.2, hw.middle_bound⟩

private theorem representative {f : SpaceTime → ℝ} (h : MemLp f 2 (volume.restrict M.Q)) :
    ∃ u : SpaceTimeL2 M.Ω M.T, ⇑u =ᵐ[ν] f := by
  rw [Model.Q, cylinder_volume] at h
  exact ⟨h.toLp _, h.coeFn_toLp⟩

/-- With matching coefficients and the model assumptions, every adjoint solution
has L² representatives satisfying all the field equations. -/
public theorem Matches.fields (hd : Matches M c ū μb φb σb D) (hM : M.Assumptions)
    (h : M.IsAdjointSolution c ū μb φb σb p q r) :
    ∃ w, Equations D w ∧ ⇑w.p =ᵐ[ν] p ∧ ⇑w.q =ᵐ[ν] q ∧ ⇑w.r =ᵐ[ν] r := by
  obtain ⟨⟨pt, rt, lp, lr, dp, dq, dr, hpt, hrt, hlp, hlr, hdq, hq, ho⟩, _⟩ := h
  obtain ⟨P, hp⟩ := representative hpt.1
  obtain ⟨Q, hQ⟩ := representative hdq.1
  obtain ⟨R, hr⟩ := representative hrt.1
  obtain ⟨V, hv⟩ := representative hpt.2.1
  obtain ⟨W, hw⟩ := representative hrt.2.1
  choose dp' hp' using fun i => representative (hlp.1.2.1 i)
  choose dq' hq' using fun i => representative (hdq.2.1 i)
  choose dr' hr' using fun i => representative (hlr.1.2.1 i)
  let w : Fields M.Ω M.T := ⟨P, Q, R, dp', dq', dr', -V, -W⟩
  have hV : ⇑(-w.vp) =ᵐ[ν] pt := by simpa [w] using hv
  have hW : ⇑(-w.vr) =ᵐ[ν] rt := by simpa [w] using hw
  have hvp := (backward_iff hp hV).mpr hpt
  have hvr := (backward_iff hr hW).mpr hrt
  obtain ⟨hpL, hrL⟩ := (laplacians (w := w) hd hp hQ hr hV hW).mpr ho
  obtain ⟨hdp, he⟩ := (elliptic_iff hM.α_pos hp hp' hpL).mpr hlp
  obtain ⟨hdr, he'⟩ := (elliptic_iff one_pos hr hr' hrL).mpr hlr
  rw [inv_one] at he'
  refine ⟨w, ⟨hdp, (weakGrad_iff hQ hq').mpr hdq, hdr, hvp, hvr, ?_, he',
    (hd.middle (w := w) hp hQ hr hq' hr' hvp he').mpr hq⟩, hp, hQ, hr⟩
  rw [hd.a]
  exact he

end

end Domains.Biology.CancerGenomics.ChemotacticAdjoint
