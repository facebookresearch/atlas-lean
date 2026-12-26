/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.State
public import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Residual
import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Reaction

/-! # Specializing the residual bound to two strong solutions -/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev

open MeasureTheory L2Slices Set Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

noncomputable section

variable {n : ℕ} {d : Data n} {M P H₀ F G C t : ℝ} {p q : Slice d}
local notation "ν" => volume.restrict d.Ω
local notation "τ" => volume.restrict (Ioo 0 d.T)

/-- The coefficient multiplying the shifted energy in the squared residual estimate.
`M` bounds the phase, `P,H₀,F,G` control `P,h,F',F''` on this range and `C` bounds
the intensity. The slice bounds occur at most linearly before squaring. -/
@[expose] public def rate (M P H₀ F G C : ℝ) (p q : Slice d) : ℝ :=
  4 * cost d.χ F (C * H₀) ((n + 1 : ℝ) * (F + G * q.D))
    (P * (d.χ + (q.B + d.χ * (1 + M) + q.L))) P ((n + 1 : ℝ) * (P + P * p.D)) ^ 2

/-- The rate is integrable in time for regular paths with the same phase bound and
any fixed coefficient controls. -/
public lemma rate_integrable {p q : ℝ → Slice d} (hp : Regular M p) (hq : Regular M q)
    (P H₀ F G C : ℝ) : Integrable (fun t => rate M P H₀ F G C (p t) (q t)) τ := by
  have k (a : ℝ) : MemLp (fun _ => a) 2 τ := memLp_const a
  have hd := ((k F).add (hq.grad.const_mul G)).const_mul (n + 1 : ℝ)
  have hr := ((k d.χ).add ((hq.nutr.add (k (d.χ * (1 + M)))).add hq.pot)).const_mul P
  have hs := ((k P).add (hp.grad.const_mul P)).const_mul (n + 1 : ℝ)
  have hu := ((hr.add (k P)).add (hs.mul_const (F + d.χ + 2))).const_mul 2
  have hv := ((hu.add (k (C * H₀))).add (k (F + d.χ + 2))).add (k 1)
  exact (((hv.add hd).add (k (shift d.χ))).add (k d.χ)).integrable_sq.const_mul 4

private lemma jet_graph {u : E n → ℝ} {Du : Fin n → E n → ℝ}
    (hu : IsWeakGradient d.Ω u Du) : jet d.Ω u Du ∈ graph d.Ω := by
  exact (jet_mem_iff hu.1 (fun i => (hu.2 i).1)).mpr hu

/-- On a bounded open domain, two good slices at the same time with the same phase bound
satisfy the difference equations if `F'` has `C¹` control on this range. -/
public theorem Slice.Good.difference (hp : p.Good M t) (hq : q.Good M t)
    (ho : IsOpen d.Ω) (hb : Bornology.IsBounded d.Ω) (hf : Control (deriv d.F) M F) :
    Difference d.χ (p.Z - q.Z) (p.U - q.U) (p.S - q.S) (p.G - q.G) (p.Y - q.Y) (p.W - q.W)
      (pack ν p.reaction - pack ν q.reaction)
      (pack ν (p.treatment t) - pack ν (q.treatment t)) := by
  let : IsFiniteMeasure ν := ⟨by simpa using hb.measure_lt_top⟩
  have hG {r : Slice d} (hr : r.Good M t) : r.G ∈ graph d.Ω :=
    jet_graph (d := d) (hf.chain ho hr.phase hr.value hr.d0 hr.grad).1
  exact Equations.difference (G₁ := p.G) (G₂ := q.G) hp.eqs hq.eqs
    (jet_graph hp.phase) (jet_graph hp.potential) (jet_graph hp.nutrient) (hG hp)
    (jet_graph hq.phase) (jet_graph hq.potential) (jet_graph hq.nutrient) (hG hq)

private lemma value_le (hp : p.Good M t) (hq : q.Good M t) (ho : IsOpen d.Ω)
    [IsFiniteMeasure ν] (hf : Control (deriv d.F) M F) :
    ‖(p.G - q.G).fst‖ ≤ F * ‖(p.Z - q.Z).fst‖ := by
  have h₁ := (hf.chain ho hp.phase hp.value hp.d0 hp.grad).1.1
  have h₂ := (hf.chain ho hq.phase hq.value hq.d0 hq.grad).1.1
  change ‖pack ν (fun x => deriv d.F (p.φ x)) - pack ν (fun x => deriv d.F (q.φ x))‖ ≤
    F * ‖pack ν p.φ - pack ν q.φ‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coe_pack_sub h₁ h₂, coe_pack_sub hp.phase.1 hq.phase.1, hp.value, hq.value]
    with x hx hy hu hv
  rw [hx, hy]
  exact hf.diff hu hv

/-- Under the standing assumptions, let two good slices at time `t` have common phase
bound `M ≥ 0`, with `C¹` controls for `P`, `h`, `F'` and `F''` on `[-M,M]`. If the
intensity is bounded by `C ≥ 0` almost everywhere on this slice, then the squared
residual is bounded by the rate times the shifted pairing. -/
public theorem Slice.Good.estimate (hp : p.Good M t) (hq : q.Good M t)
    (h : StandingAssumptions d) (hM : 0 ≤ M) (hP : Control d.P M P) (hh : Control d.h M H₀)
    (hf : Control (deriv d.F) M F) (hg : Control (deriv (deriv d.F)) M G)
    (hC : 0 ≤ C) (hc : ∀ᵐ x ∂ν, |d.c t x| ≤ C) :
    let L := principal d.χ (p.Z - q.Z) (p.U - q.U) (p.S - q.S) (p.G - q.G)
    ‖project (p.Y - q.Y) (p.W - q.W) + L‖ ^ 2 ≤
      rate M P H₀ F G C p q * ⟪L, project (p.Z - q.Z).fst (p.S - q.S).fst⟫ := by
  let : IsFiniteMeasure ν := ⟨by simpa using h.isBounded.measure_lt_top⟩
  have hd := hp.difference hq h.isOpen h.isBounded hf
  have hχ := h.χ_nonneg
  have h₁ := hP.nonneg
  have h₂ := hq.b0
  have h₃ := hq.l0
  have h₄ := hp.d0
  have ht := treatment_le hh hC hc hp.phase.1 hq.phase.1 hp.value hq.value
    hp.treatment_mem hq.treatment_mem
  have hu := hf.jet_diff_le hg h.isOpen hp.phase hq.phase hp.value hq.value
    hp.d0 hp.grad hq.d0 hq.grad
  have hr := reaction_le h.isOpen hP hχ hM h₂ h₃ hp.phase hq.phase.1 hp.nutrient.1
    hq.nutrient.1 hp.potential.1 hq.potential.1 hp.d0 hp.grad hp.value hq.value
    hq.nutrient_le hq.potential_le hp.reaction_mem hq.reaction_mem
  have hD := add_nonneg hf.nonneg (mul_nonneg hg.nonneg hq.d0)
  rw [← mul_assoc] at hu
  exact hd.residual hχ hf.nonneg (mul_nonneg hC hh.nonneg) (mul_nonneg (by positivity) hD)
    (by positivity) h₁ (by positivity) (value_le hp hq h.isOpen hf) ht hu hr

end

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
