/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticAdjoint.ForceEnergy

/-!
# Energy inequality for the adjoint difference

Test each integrated equation by its corresponding unknown. The coupled
middle test contributes two outer values. Estimate their squares and
weight the outer equations to absorb them. All three gradient terms then
occur with nonnegative weights.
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

/-- Pairing of the slice gradient with its integral over later times. -/
@[expose] public def work (g : Fin 3 → SpaceTimeL2 Ω T) (t : ℝ) :=
  ⟪gradSlice g t, gradLater g t⟫

/-- The gradient pairing is integrable and has nonnegative integral on every
final interval by the componentwise identity for later integrals. -/
public theorem work_integral (g : Fin 3 → SpaceTimeL2 Ω T) :
    Integrable (work g) μ ∧ ∀ a, 0 ≤ later μ (work g) a := by
  have hi (j : Fin 3) := inner_later_integrable (slice_integrable (g j)) (slice_integrable (g j))
  have he : work g = fun t => ∑ j, ⟪slice (g j) t, later μ (slice (g j)) t⟫ :=
    funext fun _ => PiLp.inner_apply _ _
  rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), fun a => ?_⟩
  rw [later, integral_finsetSum _ (fun j _ => (hi j).integrableOn)]
  exact Finset.sum_nonneg fun j _ => inner_later_nonneg (slice_integrable (g j)) _

private theorem young {x y : ScalarL2 Ω} {s : ℝ}
    (h : ⟪x, x⟫ + s = ⟪y, x⟫) : ‖x‖ ^ 2 + 2 * s ≤ ‖y‖ ^ 2 := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [real_inner_le_norm y x, sq_nonneg (‖y‖ - ‖x‖)]

private theorem coupled {p q r y : ScalarL2 Ω} {b c s : ℝ}
    (h : ⟪q + b • p + c • r, q⟫ + s = ⟪y, q⟫) :
    ‖q‖ ^ 2 + 2 * s ≤ 3 * ‖y‖ ^ 2 + 3 * b ^ 2 * ‖p‖ ^ 2 + 3 * c ^ 2 * ‖r‖ ^ 2 := by
  have he : ⟪q, q⟫ + s = ⟪y - b • p - c • r, q⟫ := by
    simp only [inner_add_left, inner_sub_left] at h ⊢
    linarith
  refine (young he).trans ?_
  have h₁ := (norm_sub_le (y - b • p) (c • r)).trans
    (add_le_add_left (norm_sub_le y (b • p)) _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hp : (|b| * ‖p‖) ^ 2 = b ^ 2 * ‖p‖ ^ 2 := by rw [mul_pow, sq_abs]
  have hr : (|c| * ‖r‖) ^ 2 = c ^ 2 * ‖r‖ ^ 2 := by rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg (‖y‖ - |b| * ‖p‖), sq_nonneg (‖y‖ - |c| * ‖r‖),
    sq_nonneg (|b| * ‖p‖ - |c| * ‖r‖)]

private theorem outer {u f : SpaceTimeL2 Ω T} {g : Fin 3 → SpaceTimeL2 Ω T} {a : ℝ}
    (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T) (hg : WeakGrad u g)
    (he : ZeroTerminal u a g f) :
    ∀ᵐ t ∂μ, ‖slice u t‖ ^ 2 + 2 * (a * work g t) ≤ ‖later μ (slice f) t‖ ^ 2 := by
  filter_upwards [hg.slices, he.slices hΩ hT] with t hd ht
  have hh := ht _ _ hd
  rw [real_inner_comm (gradSlice g t)] at hh
  exact young hh

private theorem middle (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T) (hw : Homogeneous D w) :
    ∀ᵐ t ∂μ, ‖slice w.q t‖ ^ 2 + 2 * (D.b * work w.dq t) ≤
      3 * ‖later μ (slice (D.reaction w)) t‖ ^ 2 + 3 * D.b ^ 2 * ‖slice w.p t‖ ^ 2 +
        3 * (D.b * D.χ) ^ 2 * ‖slice w.r t‖ ^ 2 := by
  filter_upwards [hw.dq.slices, hw.q.slices hΩ hT,
    slice_add (w.q + D.b • w.p) ((D.b * D.χ) • w.r), slice_add w.q (D.b • w.p),
    slice_smul D.b w.p, slice_smul (D.b * D.χ) w.r] with t hd ht h₁ h₂ h₃ h₄
  have hh := ht _ _ hd
  rw [Data.combination, h₁, h₂, h₃, h₄, real_inner_comm (gradSlice w.dq t)] at hh
  exact coupled hh

/-- On a smooth bounded domain and for positive final time, every homogeneous
solution satisfies an almost everywhere energy inequality with nonnegative
weights on its three gradient pairings and a constant times the remaining
energy on the right. -/
public theorem Homogeneous.estimate (hw : Homogeneous D w)
    (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T) :
    ∃ X Y Z C : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ Z ∧ 0 ≤ C ∧
      ∀ᵐ t ∂μ, w.energy t + X * work w.dp t + Y * work w.dq t + Z * work w.dr t ≤
        C * later μ w.energy t := by
  obtain ⟨A, B, C, ha, hb, hc, hp, hq, hr⟩ := D.force_energy w
  let P := 1 + 3 * D.b ^ 2
  let R := 1 + 3 * (D.b * D.χ) ^ 2
  have hP : 0 ≤ P := by unfold P; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have h₁ := D.ha
  have h₂ := D.hb
  refine ⟨P * 2 * D.a, 2 * D.b, R * 2, P * A + 3 * B + R * C,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  filter_upwards [outer hΩ hT hw.dp hw.p, middle hΩ hT hw, outer hΩ hT hw.dr hw.r]
    with t hx hy hz
  have hl := mul_le_mul_of_nonneg_left (hx.trans (hp t)) hP
  have hm := mul_le_mul_of_nonneg_left (hz.trans (hr t)) hR
  unfold Fields.energy P R at *
  linarith only [hl, hm, hy, hq t]

end

end Domains.Biology.CancerGenomics.ChemotacticAdjoint
