/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.Rouche
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex

/-!
# An explicit open disc in the image of a holomorphic function

Suppose `f` is holomorphic on a neighbourhood of the closed disc `closedBall p r`, `r > 0`, and
`δ ≤ ‖f z - f p‖` on the boundary circle. Then `f '' ball p r` contains the open disc
`ball (f p) δ`. For `‖w - f p‖ < δ`, the constant `f p - w` is smaller than `f - f p` on
the circle, so by Rouché's theorem `f - w` has as many zeros in the open disc as `f - f p`, which
vanishes at the centre.

## Main results

* `AnalyticOnNhd.ball_subset_image_ball_of_le_norm_sub`: `ball (f p) δ ⊆ f '' ball p r`.

## Implementation notes

Rouché's theorem is `MathlibExt.Analysis.Complex.Rouche.rouche_closedBall`, which compares the sums
of the divisors on the open disc. The divisor of `f - f p` there has finite support, being the
restriction of the divisor on the compact closed disc, and it is positive at the centre, since by
the identity theorem `f - f p` does not vanish near the centre. Mathlib's
`DiffContOnCl.ball_subset_image_closedBall` gives the smaller disc `ball (f p) (δ / 2)` inside the
image of the closed disc.

## References

* [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§5.5)][lebl2026gcca]
-/

open Metric Filter Topology

public section

/-- **A boundary separation bound gives an explicit open disc in the image.** Let $f$ be
holomorphic on a neighbourhood of the closed disc $\overline{\Delta_r(p)} \subset \mathbb{C}$, with
$r > 0$, and suppose that every point $z$ of the boundary circle $|z - p| = r$ satisfies
$\delta \le |f(z) - f(p)|$. Then $f$ maps the open disc $\Delta_r(p)$ onto a set containing the
open disc $\Delta_\delta(f(p))$ of radius $\delta$ about $f(p)$. No injectivity of $f$ is
assumed.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§5.5, proof
of Theorem 5.5.1 and the explicit bound noted after it, pp. 144–145)][lebl2026gcca], for
$\delta > 0$; for $\delta \le 0$ the disc $\Delta_\delta(f(p))$ is empty, and dropping that
hypothesis is derived here. -/
theorem AnalyticOnNhd.ball_subset_image_ball_of_le_norm_sub {f : ℂ → ℂ} {p : ℂ} {r δ : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall p r)) (hr : 0 < r)
    (hδ : ∀ z ∈ sphere p r, δ ≤ ‖f z - f p‖) :
    ball (f p) δ ⊆ f '' ball p r := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  have hδpos : 0 < δ := (norm_nonneg _).trans_lt hw
  have hp : p ∈ ball p r := mem_ball_self hr
  set f₁ : ℂ → ℂ := fun z => f z - f p with hf₁_def
  have hf₁ : AnalyticOnNhd ℂ f₁ (closedBall p r) := fun z hz => (hf z hz).sub analyticAt_const
  have hf₁b : AnalyticOnNhd ℂ f₁ (ball p r) := hf₁.mono ball_subset_closedBall
  -- Rouché: `f - f p` and `f - w = (f - f p) + (f p - w)` have equal zero counts.
  have hR := MathlibExt.Analysis.Complex.Rouche.rouche_closedBall hr hf₁ (g := fun _ => f p - w)
    (fun _ _ => analyticAt_const) fun z hz => by
      rw [norm_sub_rev]
      exact hw.trans_le (hδ z hz)
  have hfw : (fun z => f₁ z + (f p - w)) = fun z => f z - w := by
    funext z
    simp only [hf₁_def]
    ring
  rw [hfw] at hR
  -- By the identity theorem, `f - f p` does not vanish near `p`.
  have hnot : ¬ f₁ =ᶠ[𝓝 p] 0 := by
    intro h
    have h0 := hf₁.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_closedBall p r).isPreconnected (mem_closedBall_self hr.le) h
    have hz : p + r ∈ sphere p r := by simp [abs_of_pos hr]
    have h1 := hδ _ hz
    have h2 : f₁ (p + r) = 0 := h0 (sphere_subset_closedBall hz)
    simp only [hf₁_def] at h2
    rw [h2, norm_zero] at h1
    linarith
  -- So the divisor of `f - f p` on the open disc is at least `1` at `p`.
  have hdiv_p : 1 ≤ MeromorphicOn.divisor f₁ (ball p r) p := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf₁b hp]
    have hne0 : analyticOrderAt f₁ p ≠ 0 :=
      analyticOrderAt_ne_zero.2 ⟨hf₁ p (mem_closedBall_self hr.le), by simp [hf₁_def]⟩
    have hnetop : analyticOrderAt f₁ p ≠ ⊤ := fun h => hnot (analyticOrderAt_eq_top.1 h)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hnetop
    rw [← hn] at hne0 ⊢
    have : n ≠ 0 := by exact_mod_cast hne0
    simp only [ENat.map_natCast, WithTop.untop₀_coe]
    omega
  -- Its support is finite: it lies in the support of the divisor on the compact closed disc.
  have hfin : (Function.support (MeromorphicOn.divisor f₁ (ball p r))).Finite := by
    refine ((MeromorphicOn.divisor f₁ (closedBall p r)).finiteSupport
      (isCompact_closedBall p r)).subset fun z hz => ?_
    have hzb : z ∈ ball p r := by
      by_contra hzb
      exact hz (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hzb)
    rw [Function.mem_support] at hz ⊢
    rwa [MeromorphicOn.AnalyticOnNhd.divisor_apply hf₁ (ball_subset_closedBall hzb),
      ← MeromorphicOn.AnalyticOnNhd.divisor_apply hf₁b hzb]
  have hcount : 1 ≤ ∑ᶠ z, MeromorphicOn.divisor f₁ (ball p r) z :=
    hdiv_p.trans (single_le_finsum p hfin fun z => by
      simpa using MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf₁b z)
  -- If `f - w` had no zero in the open disc, its divisor there would vanish.
  by_contra hcon
  have hfwb : AnalyticOnNhd ℂ (fun z => f z - w) (ball p r) :=
    fun z hz => (hf z (ball_subset_closedBall hz)).sub analyticAt_const
  have hzero (z : ℂ) : MeromorphicOn.divisor (fun z => f z - w) (ball p r) z = 0 := by
    by_cases hz : z ∈ ball p r
    · have h0 : analyticOrderAt (fun z => f z - w) z = 0 :=
        analyticOrderAt_eq_zero.2 (Or.inr (sub_ne_zero.2 fun h => hcon ⟨z, hz, h⟩))
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hfwb hz, h0]
      rfl
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz
  rw [hR] at hcount
  simp [hzero] at hcount
