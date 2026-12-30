/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Meromorphy from a logarithmic derivative bound

A function `H` that is holomorphic on a punctured neighbourhood of `a ∈ ℂ`, with values in a complex
Banach space, is meromorphic at `a` as soon as `(z - a) • H' z = O(H z)` as `z → a`
(`MeromorphicAt.of_isBigO_sub_smul_deriv`). The bound holds for the solutions of a linear system
with a logarithmic pole at `a`.
-/

public section

open Asymptotics Filter Metric Set
open scoped Topology

namespace MeromorphicAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- On the punctured closed ball of radius `ρ` around `a`, a function with
`‖(w - a) • H' w‖ ≤ n * ‖H w‖` is bounded at `z` by `(ρ / ‖z - a‖) ^ n` times its bound on the
sphere. -/
private lemma norm_le_mul_div_pow {H H' : ℂ → E} {a : ℂ} {ρ C : ℝ} {n : ℕ}
    (hd : ∀ w ∈ closedBall a ρ, w ≠ a → HasDerivAt H (H' w) w)
    (hb : ∀ w ∈ closedBall a ρ, w ≠ a → ‖(w - a) • H' w‖ ≤ n * ‖H w‖)
    (hC : ∀ w ∈ sphere a ρ, ‖H w‖ ≤ C) {z : ℂ} (hz : z ∈ closedBall a ρ) (hza : z ≠ a) :
    ‖H z‖ ≤ C * (ρ / ‖z - a‖) ^ n := by
  have hpos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  have hle : ‖z - a‖ ≤ ρ := mem_closedBall_iff_norm.mp hz
  have hρ : 0 < ρ := hpos.trans_le hle
  set q : ℝ := ρ / ‖z - a‖
  have hq : 1 ≤ q := (one_le_div hpos).mpr hle
  have hq₀ : 0 < q := one_pos.trans_le hq
  -- The path `c` runs from the sphere to `z` along a radius, with `c' = -(c - a)`.
  let c : ℝ → ℂ := fun t ↦ a + (Real.exp (-t) * q : ℝ) * (z - a)
  have hcn (t : ℝ) : ‖c t - a‖ = Real.exp (-t) * ρ := by
    rw [show c t - a = (Real.exp (-t) * q : ℝ) * (z - a) from add_sub_cancel_left _ _, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc,
      div_mul_cancel₀ _ hpos.ne']
  have hca (t : ℝ) : c t ≠ a := by
    rw [← sub_ne_zero, ← norm_pos_iff, hcn]
    positivity
  have hcb {t : ℝ} (ht : 0 ≤ t) : c t ∈ closedBall a ρ := by
    rw [mem_closedBall_iff_norm, hcn]
    exact mul_le_of_le_one_left hρ.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hcd (t : ℝ) : HasDerivAt c (-(c t - a)) t := by
    have h : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) * q) (-(Real.exp (-t) * q)) t := by
      simpa using (hasDerivAt_neg t).exp.mul_const q
    simpa [c] using (h.ofReal_comp.mul_const (z - a)).const_add a
  have hHd {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t ↦ H (c t)) (-(c t - a) • H' (c t)) t :=
    (hd _ (hcb ht) (hca t)).scomp t (hcd t)
  have h₀ : ‖H (c 0)‖ ≤ C := hC _ (by rw [mem_sphere_iff_norm, hcn]; simp)
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (δ := C) (K := n) (ε := 0)
    (fun t ht ↦ (hHd ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hHd ht.1).hasDerivWithinAt) h₀
    (fun t ht ↦ by
      rw [add_zero, neg_smul, norm_neg]
      exact hb _ (hcb ht.1) (hca t)) (Real.log q) ⟨Real.log_nonneg hq, le_rfl⟩
  have hend : c (Real.log q) = z := by
    have h : Real.exp (-Real.log q) * q = 1 := by
      rw [Real.exp_neg, Real.exp_log hq₀, inv_mul_cancel₀ hq₀.ne']
    simp only [c, h, Complex.ofReal_one, one_mul, add_sub_cancel]
  rwa [hend, gronwallBound_ε0, sub_zero, mul_comm (n : ℝ), Real.exp_mul, Real.exp_log hq₀,
    Real.rpow_natCast] at key

/-- **A logarithmic derivative bound gives meromorphy.** Let $E$ be a complex Banach space,
$a \in \mathbb{C}$ and $H, H' : \mathbb{C} \to E$. Suppose that $H$ has complex derivative $H'(z)$
at every $z \ne a$ near $a$, and that $(z - a)\,H'(z) = O(H(z))$ as $z \to a$, $z \ne a$. Then $H$
is meromorphic at $a$. -/
theorem of_isBigO_sub_smul_deriv [CompleteSpace E] {H H' : ℂ → E} {a : ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] a, HasDerivAt H (H' z) z)
    (hb : (fun z ↦ (z - a) • H' z) =O[𝓝[≠] a] H) : MeromorphicAt H a := by
  obtain ⟨M, hM⟩ := hb.bound
  obtain ⟨n, hn⟩ := exists_nat_ge M
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp (hd.and hM))
  set ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hρr : closedBall a ρ ⊆ ball a r := closedBall_subset_ball (half_lt_self hr)
  have hd' (w : ℂ) (hw : w ∈ closedBall a ρ) (hwa : w ≠ a) : HasDerivAt H (H' w) w :=
    (h w (hρr hw) hwa).1
  obtain ⟨C, hC⟩ := (isCompact_sphere a ρ).exists_bound_of_continuousOn (f := H) fun w hw ↦
    (hd' w (sphere_subset_closedBall hw)
      (ne_of_mem_sphere hw hρ.ne')).continuousAt.continuousWithinAt
  -- `(z - a) ^ n • H z` is bounded near `a`, so its singularity is removable.
  let f : ℂ → E := fun z ↦ (z - a) ^ n • H z
  have hfb : ∀ z ∈ ball a ρ \ {a}, ‖f z‖ ≤ C * ρ ^ n := by
    rintro z ⟨hz, hza⟩
    have hpos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
    calc ‖f z‖ = ‖z - a‖ ^ n * ‖H z‖ := by rw [norm_smul, norm_pow]
      _ ≤ ‖z - a‖ ^ n * (C * (ρ / ‖z - a‖) ^ n) := by
          gcongr
          exact norm_le_mul_div_pow hd' (fun w hw hwa ↦ (h w (hρr hw) hwa).2.trans (by gcongr)) hC
            (ball_subset_closedBall hz) hza
      _ = C * ρ ^ n := by rw [div_pow]; field_simp
  have hfd : DifferentiableOn ℂ f (ball a ρ \ {a}) := fun z ⟨hz, hza⟩ ↦
    (((differentiableAt_id.sub_const a).pow n).smul
      (hd' z (ball_subset_closedBall hz) hza).differentiableAt).differentiableWithinAt
  have hg := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds a hρ) hfd
    ⟨C * ρ ^ n, forall_mem_image.mpr hfb⟩
  set g : ℂ → E := Function.update f a (limUnder (𝓝[≠] a) f)
  refine ⟨n + 1, ?_⟩
  have hga : AnalyticAt ℂ (fun z ↦ (z - a) • g z) a :=
    (analyticAt_id.sub analyticAt_const).smul (hg.analyticAt (ball_mem_nhds a hρ))
  convert! hga using 1
  funext z
  rcases eq_or_ne z a with rfl | hza
  · simp
  · simp [g, f, Function.update_of_ne hza, pow_succ', mul_smul]

end MeromorphicAt
