/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.RoundCircle
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Algebra.Field.Periodic

/-!
# Comparison with ellipses

Consider a smooth regular simple loop of period one. If each parameter gap
shorter than one period contains at most one interior chord witness, the
rounded comparison common to all nondegenerate ellipses passes to the loop.
A shift of parameter puts a maximum of the norm at zero.
-/

@[expose] public section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff

variable {f : ℝ → R3}

private theorem at_max (hf : SmoothLoop f) (hu : UniqueMiddle f)
    (he : ∀ x, ‖f x‖ ≤ ‖f 0‖) (g : ℝ → R3)
    (hg : ∀ (H : R3 →L[ℝ] ℝ) (x y z : R3), H y = 1 → H z = 0 → z ≠ 0 →
      RoundedTo (fun t : ℝ => x + ((1 - Real.cos (2 * Real.pi * t)) / 2) • y +
        Real.sin (2 * Real.pi * t) • z) g) : RoundedTo f g := by
  obtain ⟨s⟩ := hf.scales
  have bot (p : ℝ × ℝ) (h : p ∈ s.pairs) (e : p.2 = p.1 + s.δ) :
      RoundedTo (s.capped p) g := by
    obtain ⟨H, a, b, ha, hb, hG⟩ := Scales.short_graphs h e
    obtain ⟨d, hd, z, hz, hn, hL⟩ := hG.lens
    have hy : H ((s.arc p ∘ a) 1 - (s.arc p ∘ a) 0) = 1 := by
      rw [map_sub, (hG.height 1 (by simp)).1]
      ring
    exact (ha.tour_iff hb (Scales.paired h) (Scales.capped_loop h)
      (Scales.capped_rise h) g).mp ((hL g).mpr
        ((lens_iff hd hy hz hn _ g).mpr (hg H _ _ _ hy hz hn)))
  obtain ⟨a, b, h, k, hc⟩ := s.reach_long he hu (fun p => RoundedTo (s.capped p) g)
    (fun _ h => (s.family.projects h).stable g) (fun a b h e => bot (a, b) h e)
  exact (Scales.long_edge (s := s) (p := (a, b)) h (by dsimp; linarith) g).mp hc

/-- Let a smooth regular simple loop of period one have at most one
interior chord witness in each parameter gap shorter than one period.
Suppose each ellipse below, with diameter vector projecting to one
and nonzero transverse vector projecting to zero, has eventual rounded
comparison with `g`. Then a smooth ambient isotopy takes the loop to `g`
pointwise at time one. -/
theorem SmoothLoop.compare_ellipses (hf : SmoothLoop f) (hu : UniqueMiddle f) (g : ℝ → R3)
    (hg : ∀ (H : R3 →L[ℝ] ℝ) (x y z : R3), H y = 1 → H z = 0 → z ≠ 0 →
      RoundedTo (fun t : ℝ => x + ((1 - Real.cos (2 * Real.pi * t)) / 2) • y +
        Real.sin (2 * Real.pi * t) • z) g) : Carries f g := by
  obtain ⟨a, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hf.smooth.continuous.norm.continuousOn
  let w := fun t => f (t + a)
  have hw : SmoothLoop w := by
    refine ⟨hf.smooth.comp (contDiff_id.add contDiff_const), ?_, ?_, ?_⟩
    · intro t
      unfold w
      rw [add_right_comm, hf.periodic]
    · intro t
      rw [show deriv w t = deriv f (t + a) from deriv_comp_add_const _ _ _]
      exact hf.regular _
    · intro x y h k
      exact hf.simple (x + a) (y + a) (by linarith) (by linarith)
  have hwu : UniqueMiddle w := by
    intro x y h s hs t ht p q
    have e := hu (x + a) (y + a) (by linarith) (s + a)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ (t + a)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ p q
    exact add_right_cancel e
  have hwe (x : ℝ) : ‖w x‖ ≤ ‖w 0‖ := by
    obtain ⟨y, hy, ey⟩ := hf.periodic.exists_mem_Ico₀ zero_lt_one (x + a)
    unfold w
    rw [ey, zero_add]
    exact hm (Ico_subset_Icc_self hy)
  apply (hf.roundedTo_iff g).mp
  exact (hf.loop.roundedTo_comp hf.localRise (r := fun t => t + a)
    (continuous_id.add continuous_const) (fun _ _ h => by dsimp; linarith)
    (fun t => by ring) g).mp (at_max hw hwu hwe g hg)

private theorem simple_of_periodic {p : ℝ} (hp : 0 < p)
    (h : Function.Periodic f p) (hi : InjOn f (Ico 0 p))
    {x y : ℝ} (hl : x < y) (hr : y < x + p) : f x ≠ f y := by
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico hp x 0
  rw [zero_add] at hn
  intro e
  by_cases he : y - n • p < p
  · have eq := hi hn ⟨by linarith [hn.1], he⟩
      (by rw [h.sub_zsmul_eq, h.sub_zsmul_eq, e])
    linarith
  · have eq := hi hn (show y - n • p - p ∈ Ico 0 p from
      ⟨by linarith, by linarith [hn.2]⟩) (by
        rw [h.sub_zsmul_eq, h.sub_eq, h.sub_zsmul_eq, e])
    linarith

/-- Changing the period from a positive `p` to one identifies smooth
regular simple loops with smooth `p`-periodic immersions injective on
the half-open fundamental interval `[0,p)`. -/
theorem rescale_iff {p : ℝ} (hp : 0 < p) :
    SmoothLoop (fun t => f (p * t)) ↔ ContDiff ℝ ∞ f ∧ Function.Periodic f p ∧
      InjOn f (Ico 0 p) ∧ ∀ t, deriv f t ≠ 0 := by
  constructor
  · intro h
    let g := fun t => f (p * t)
    have eq (t) : g (t / p) = f t := by simp [g, mul_div_cancel₀ _ hp.ne']
    have ht : f = g ∘ (fun t => t / p) := funext fun t => (eq t).symm
    refine ⟨ht.symm ▸ (show ContDiff ℝ ∞ (g ∘ fun t => t / p) from
      h.smooth.comp (contDiff_id.div_const _)), ?_, ?_, ?_⟩
    · intro t
      rw [← eq, ← eq t, add_div, div_self hp.ne']
      exact h.periodic _
    · intro x hx y hy e
      have hl (a b) (ha : a ∈ Ico 0 p) (hb : b ∈ Ico 0 p) (hab : a < b) :
          f a ≠ f b := by
        rw [← eq a, ← eq b]
        exact h.simple _ _ (div_lt_div_of_pos_right hab hp)
          (((div_lt_one hp).mpr hb.2).trans_le (le_add_of_nonneg_left (div_nonneg ha.1 hp.le)))
      exact le_antisymm (le_of_not_gt fun e' => hl _ _ hy hx e' e.symm)
        (le_of_not_gt fun e' => hl _ _ hx hy e' e)
    · intro t
      have d : HasDerivAt (fun t => t / p) (1 / p) t := (hasDerivAt_id' _).div_const _
      have k := ((h.smooth.differentiable (by norm_num) (t / p)).hasDerivAt.scomp t d).deriv
      rw [ht, k]
      exact smul_ne_zero (one_div_ne_zero hp.ne') (h.regular _)
  · rintro ⟨hc, h, hi, hd⟩
    refine ⟨hc.comp (contDiff_const.mul contDiff_id), ?_, ?_, ?_⟩
    · intro t
      dsimp only
      rw [mul_add, mul_one, h]
    · intro t
      have d : HasDerivAt (fun t => p * t) p t := by
        simpa using (hasDerivAt_id' t).const_mul p
      exact ((hc.differentiable (by norm_num) _).hasDerivAt.scomp t d).deriv.symm ▸
        smul_ne_zero hp.ne' (hd _)
    · intro x y hl hr
      exact simple_of_periodic hp h hi (mul_lt_mul_of_pos_left hl hp)
        (by simpa [mul_add] using mul_lt_mul_of_pos_left hr hp)

end MathlibExt.Topology.Knot.CappedArc
