/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.PowerBound
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Linarith

/-!
# Holomorphic descent on the punctured disk

When the deck difference has zero `b`th power, the finite exponential at order `b`
cancels the deck transformation. Local branches of the logarithm pull back holomorphic
frames. A chosen dual family supplies a nonzero minor at one point.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

variable {b k : ℕ} {z : ℂ} {p : ℤ}
local notation "L" => EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ
local notation "π₁" => Function.Periodic.qParam 1
local notation "ι₁" => Function.Periodic.invQParam 1

/-- A subspace-valued map has an analytic frame of size `k` near a point
if a family analytic there is a frame throughout some neighborhood. -/
def FramedAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (k : ℕ)
    (U : ℂ → Submodule ℂ F) (z : ℂ) : Prop :=
  ∃ s : Fin k → ℂ → F, (∀ i, AnalyticAt ℂ (s i) z) ∧
    ∀ᶠ t in nhds z, IsFrame (U t) (fun i => s i t)

/-- The untwisted level in Euclidean coordinates, on the cover. -/
def untwisted (b : ℕ) (p : ℤ) (z : ℂ) : Submodule ℂ E :=
  (level H p z).map (flow H b (-z)).toLinearMap

/-- The untwisted level on the cover is periodic when the deck difference
is killed by its `b`th power. -/
theorem untwisted_periodic (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) (p : ℤ) :
    Function.Periodic (untwisted H b p) 1 := by
  intro t
  unfold untwisted
  by_cases ht : 0 < t.im
  · rw [flow_level H hT ht, ← Submodule.map_comp]
    congr 1
    ext1 x
    change flow H b (-(t + 1)) (flow H b 1 x) = flow H b (-t) x
    rw [← flow_add H hT, show -(t + 1) + 1 = -t by ring]
  rw [level, level, H.F_outside t (le_of_not_gt ht), H.F_outside (t + 1)
    (by simpa using le_of_not_gt ht)]
  simp

/-- The value of the untwisted level at the principal lift, used to descend the family to the
punctured unit disk. -/
def descended (b : ℕ) (p : ℤ) (t : ℂ) : Submodule ℂ E := untwisted H b p (ι₁ t)

/-- When the deck difference has zero `b`th power, evaluating the descended space at order
`b` on the exponential cover recovers the untwisted space for every lift. -/
theorem descended_q (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) (p : ℤ) (z : ℂ) :
    descended H b p (π₁ z) = untwisted H b p z :=
  by
    unfold descended
    apply periodic_fibre (untwisted_periodic H hT p)
    exact Function.Periodic.qParam_right_inv one_ne_zero (Function.Periodic.qParam_ne_zero z)

/-- A local analytic lift centered at the principal lift of a nonzero point. -/
theorem local_lift {t : ℂ} (ht : t ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g t ∧ g t = ι₁ t ∧ ∀ᶠ u in nhds t, π₁ (g u) = u := by
  refine ⟨fun u => ι₁ t + ι₁ (u / t), ?_, ?_, ?_⟩
  · have h : AnalyticAt ℂ (fun u => u / t) t := analyticAt_id.div_const
    have hl := h.clog (by simp [ht])
    exact analyticAt_const.add (analyticAt_const.mul hl)
  · simp [ht, Function.Periodic.invQParam]
  filter_upwards [eventually_ne_nhds ht] with u hu
  have he (v w : ℂ) : π₁ (v + w) = π₁ v * π₁ w := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, mul_add, Complex.exp_add]
  rw [he, Function.Periodic.qParam_right_inv one_ne_zero ht,
    Function.Periodic.qParam_right_inv one_ne_zero (div_ne_zero hu ht),
    mul_div_cancel₀ _ ht]

/-- The principal lift of a nonzero point of the open unit disk has positive height by
`Function.Periodic.im_invQParam_pos_of_norm_lt_one`. -/
theorem lift_positive {t : ℂ} (ht : t ≠ 0) (hu : ‖t‖ < 1) : 0 < (ι₁ t).im :=
  Function.Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one hu ht

/-- When the deck difference has zero `b`th power, the descended level at order `b` has a
local analytic frame at every point of the punctured unit disk. Its size `k` is the rank of
the original level at `i`. -/
theorem descended_framed (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0)
    (hk : Module.finrank ℂ (level H p Complex.I) = k) {t : ℂ} (ht : t ≠ 0) (hu : ‖t‖ < 1) :
    FramedAt k (descended H b p) t := by
  obtain ⟨g, dg, hg, hq⟩ := local_lift ht
  obtain ⟨s, ds, hs⟩ := local_frame H hk (show 0 < (g t).im by rw [hg]; exact lift_positive ht hu)
  refine ⟨fun i u => flow H b (-g u) (s i (g u)), fun i => ?_, ?_⟩
  · apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [dg.eventually_analyticAt, ((ds i).comp dg).eventually_analyticAt] with u h₁ h₂
    exact flow_differentiable H b h₁.differentiableAt.neg h₂.differentiableAt
  filter_upwards [hq, dg.continuousAt.eventually hs] with u hu' hs'
  rw [show descended H b p u = untwisted H b p (g u) by rw [← descended_q H hT, hu']]
  exact hs'.image (flow_injective H hT _)

/-- Suppose the deck difference has zero `b`th power and the level at `i` has rank `k`.
There exist `k` continuous complex-linear functionals and a natural exponent `m` such that
near the puncture the descended level admits frames whose minor for these functionals is
nonzero and dominates in norm every minor multiplied by `t ^ m`. Each comparison minor
uses any `k` selections from the functionals and the coordinate projections. -/
theorem descended_minors (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0)
    (hk : Module.finrank ℂ (level H p Complex.I) = k) :
    ∃ (l : Fin k ⊕ Fin r → L) (m : ℕ), (∀ j, l (.inr j) = EuclideanSpace.proj j) ∧
      ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, ∃ v : Fin k → E,
        IsFrame (descended H b p t) v ∧ (samples v (l ∘ Sum.inl)).det ≠ 0 ∧
          ∀ a : Fin k → Fin k ⊕ Fin r,
            ‖t ^ m * (samples v (l ∘ a)).det‖ ≤ ‖(samples v (l ∘ Sum.inl)).det‖ := by
  have hi : 0 < ‖π₁ Complex.I‖ :=
    norm_pos_iff.mpr (Function.Periodic.qParam_ne_zero _)
  obtain ⟨y, hy⟩ := small_q (div_pos hi (by norm_num : (0 : ℝ) < 8))
  let c := ((max 1 y : ℝ) : ℂ) * Complex.I
  have hc : c.im = max 1 y := by simp [c]
  have hc' : 1 ≤ c.im := by rw [hc]; exact le_max_left _ _
  have hq := hy c (by rw [hc]; exact le_max_right _ _)
  obtain ⟨u, _, hu⟩ := local_frame H hk (zero_lt_one.trans_le hc')
  have hs := hu.self_of_nhds
  obtain ⟨l, hl⟩ := exists_dual (hs.image (flow_injective H hT (-c))).independent
  let d : Fin k ⊕ Fin r → L := Sum.elim l EuclideanSpace.proj
  have h₀ : minor H b c (fun i => u i c) (d ∘ Sum.inl) ≠ 0 := by
    change (samples _ l).det ≠ 0
    rw [isDual_iff_samples.mp hl, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨Y, m, _, hm⟩ := minor_power H hT hk d Sum.inl hc' hq hs h₀
  refine ⟨d, m, fun i => rfl, ?_⟩
  have ht : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, Y < (ι₁ t).im :=
    (Function.Periodic.invQParam_tendsto zero_lt_one).eventually
      (Filter.tendsto_comap.eventually (Filter.eventually_gt_atTop Y))
  filter_upwards [ht, self_mem_nhdsWithin,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with t hv ht' hball
  have ht₀ : t ≠ 0 := ht'
  obtain ⟨s, _, he⟩ := local_frame H hk
    (lift_positive ht₀ (by simpa [Metric.mem_ball] using hball))
  have hf := he.self_of_nhds
  obtain ⟨hne, h⟩ := hm (ι₁ t) hv _ hf
  refine ⟨_, hf.image (flow_injective H hT (-(ι₁ t))), hne, ?_⟩
  rw [Function.Periodic.qParam_right_inv one_ne_zero ht₀] at h
  exact h

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
