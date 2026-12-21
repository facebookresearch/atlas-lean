/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.Basic

/-!
# Continuous solutions of parametric equations and their derivatives

For an equation $G(x(t), t) = c(t)$ in a real unknown $x(t)$ depending on a parameter $t$:

## Main results

* `continuousAt_of_eq_of_strictAnti`: if $G$ is jointly continuous and strictly decreasing in its
  first argument, and $c$ is continuous at $t_0$, the solution $x$ is continuous at $t_0$.
* `hasDerivAt_of_implicit`: if $F(x(s), s) = F(x(s_0), s_0)$ near $s_0$, $x$ is continuous at
  $s_0$, $F$ has partial derivatives $F_x$ in its first argument near $(x(s_0), s_0)$, jointly
  continuous and nonzero at that point, and $s \mapsto F(x(s_0), s)$ has derivative $a$ at $s_0$,
  then $x$ has derivative $-a / F_x(x(s_0), s_0)$ at $s_0$.

## Implementation notes

Mathlib's bivariate implicit function theorem (`implicitFunctionOfBivariate`) constructs the
solution from the strict differentiability of $F$ at the point. `hasDerivAt_of_implicit` takes the
solution as given and continuous, and asks for the derivative of $F$ in its second argument only
along $s \mapsto (x(s_0), s)$ at $s_0$; the mean value theorem in the first argument gives the rest.
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.Analysis.Calculus

/-- **Solutions of parametric strictly decreasing equations are continuous.** Let $T$ be a
topological space, let $G : \mathbb{R} \times T \to \mathbb{R}$ be jointly continuous and strictly
decreasing in its first argument, and let $c : T \to \mathbb{R}$ be continuous at $t_0$. If
$x : T \to \mathbb{R}$ satisfies $G(x(t), t) = c(t)$ for every $t$, then $x$ is continuous at
$t_0$.

Source: derived here. -/
theorem continuousAt_of_eq_of_strictAnti {T : Type*} [TopologicalSpace T]
    {G : ℝ → T → ℝ} {c : T → ℝ} {x : T → ℝ} {t₀ : T}
    (hG : Continuous fun p : ℝ × T => G p.1 p.2) (hanti : ∀ t, StrictAnti fun y => G y t)
    (hc : ContinuousAt c t₀) (hx : ∀ t, G (x t) t = c t) : ContinuousAt x t₀ := by
  have hcont : ∀ y, ContinuousAt (fun t => G y t - c t) t₀ := fun y =>
    ((hG.comp (continuous_const.prodMk continuous_id)).continuousAt).sub hc
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have h0 : 0 < G a t₀ - c t₀ := by
      rw [← hx t₀]
      exact sub_pos.2 (hanti t₀ ha)
    filter_upwards [(hcont a).eventually (lt_mem_nhds h0)] with t ht
    by_contra hle
    have h1 : G a t ≤ G (x t) t := (hanti t).antitone (not_lt.1 hle)
    rw [hx t] at h1
    linarith
  · have h0 : G b t₀ - c t₀ < 0 := by
      rw [← hx t₀]
      exact sub_neg.2 (hanti t₀ hb)
    filter_upwards [(hcont b).eventually (gt_mem_nhds h0)] with t ht
    by_contra hle
    have h1 : G (x t) t ≤ G b t := (hanti t).antitone (not_lt.1 hle)
    rw [hx t] at h1
    linarith

/-- **The derivative of a continuous implicitly defined function.** Let
$F, F_x : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, $x : \mathbb{R} \to \mathbb{R}$ and
$s_0, a \in \mathbb{R}$. Suppose that for $(y, s)$ near $(x(s_0), s_0)$ the function
$w \mapsto F(w, s)$ has derivative $F_x(y, s)$ at $y$, that $F_x$ is jointly continuous at
$(x(s_0), s_0)$ with $F_x(x(s_0), s_0) \neq 0$, that $x$ is continuous at $s_0$, that
$F(x(s), s) = F(x(s_0), s_0)$ for $s$ near $s_0$, and that $s \mapsto F(x(s_0), s)$ has derivative
$a$ at $s_0$. Then $x$ has derivative $-a / F_x(x(s_0), s_0)$ at $s_0$.

Source: derived here. -/
theorem hasDerivAt_of_implicit {F Fx : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {s₀ a : ℝ}
    (hFx : ∀ᶠ p in 𝓝 (x s₀, s₀), HasDerivAt (fun y => F y p.2) (Fx p.1 p.2) p.1)
    (hcont : ContinuousAt (fun p : ℝ × ℝ => Fx p.1 p.2) (x s₀, s₀)) (hne : Fx (x s₀) s₀ ≠ 0)
    (hx : ContinuousAt x s₀) (heq : ∀ᶠ s in 𝓝 s₀, F (x s) s = F (x s₀) s₀)
    (ha : HasDerivAt (fun s => F (x s₀) s) a s₀) :
    HasDerivAt x (-a / Fx (x s₀) s₀) s₀ := by
  set x₀ := x s₀ with hx₀
  -- A box around `(x₀, s₀)` on which `F` has the partial derivatives `Fx`.
  obtain ⟨δ, hδ, hbox⟩ := Metric.eventually_nhds_iff_ball.1 hFx
  have hnear : ∀ᶠ s in 𝓝 s₀, dist s s₀ < δ ∧ dist (x s) x₀ < δ := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ, hx.eventually (Metric.ball_mem_nhds x₀ hδ)]
      with s hs hxs
    exact ⟨hs, hxs⟩
  -- The derivative in the first argument on the segment from `x₀` to `y` at the height `s`.
  have hseg : ∀ s y, dist s s₀ < δ → dist y x₀ < δ → ∀ z, dist z x₀ ≤ dist y x₀ →
      HasDerivAt (fun w => F w s) (Fx z s) z := by
    intro s y hs hy z hz
    have hmem : (z, s) ∈ Metric.ball (x₀, s₀) δ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (lt_of_le_of_lt hz hy) hs
    exact hbox _ hmem
  -- The mean value theorem on that segment.
  have hmvt : ∀ s y, dist s s₀ < δ → dist y x₀ < δ →
      ∃ ξ, dist ξ x₀ ≤ dist y x₀ ∧ Fx ξ s * (y - x₀) = F y s - F x₀ s := by
    intro s y hs hy
    rcases lt_trichotomy y x₀ with hlt | heq' | hgt
    · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun w => F w s) (fun w => Fx w s) hlt
        (fun z hz => (hseg s y hs hy z (by
          rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [hz.2]),
            abs_of_neg (by linarith)]
          linarith [hz.1])).continuousAt.continuousWithinAt)
        (fun z hz => hseg s y hs hy z (by
          rw [Real.dist_eq, Real.dist_eq, abs_of_neg (by linarith [hz.2]),
            abs_of_neg (by linarith)]
          linarith [hz.1]))
      refine ⟨ξ, ?_, ?_⟩
      · rw [Real.dist_eq, Real.dist_eq, abs_of_neg (by linarith [hξ.2]), abs_of_neg (by linarith)]
        linarith [hξ.1]
      · rw [hξeq]
        field_simp [sub_ne_zero.2 hlt.ne']
        ring
    · exact ⟨x₀, by simp, by rw [heq']; ring⟩
    · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun w => F w s) (fun w => Fx w s) hgt
        (fun z hz => (hseg s y hs hy z (by
          rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [hz.1]),
            abs_of_pos (by linarith)]
          linarith [hz.2])).continuousAt.continuousWithinAt)
        (fun z hz => hseg s y hs hy z (by
          rw [Real.dist_eq, Real.dist_eq, abs_of_pos (by linarith [hz.1]),
            abs_of_pos (by linarith)]
          linarith [hz.2]))
      refine ⟨ξ, ?_, ?_⟩
      · rw [Real.dist_eq, Real.dist_eq, abs_of_pos (by linarith [hξ.1]), abs_of_pos (by linarith)]
        linarith [hξ.2]
      · rw [hξeq]
        field_simp [sub_ne_zero.2 hgt.ne']
  classical
  -- The mean value points, chosen for each `s`.
  let ξ : ℝ → ℝ := fun s => if h : ∃ ξ, dist ξ x₀ ≤ dist (x s) x₀ ∧
      Fx ξ s * (x s - x₀) = F (x s) s - F x₀ s then h.choose else x₀
  have hξ : ∀ᶠ s in 𝓝 s₀, dist (ξ s) x₀ ≤ dist (x s) x₀ ∧
      Fx (ξ s) s * (x s - x₀) = F (x s) s - F x₀ s := by
    filter_upwards [hnear] with s hs
    have h := hmvt s (x s) hs.1 hs.2
    simp only [ξ, h, ↓reduceDIte]
    exact h.choose_spec
  have hξlim : Tendsto ξ (𝓝 s₀) (𝓝 x₀) := by
    have hxlim : Tendsto (fun s => dist (x s) x₀) (𝓝 s₀) (𝓝 0) := by
      have := (hx.tendsto.dist (tendsto_const_nhds (x := x₀)))
      simpa [hx₀] using this
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (hξ.mono fun _ h => h.1) hxlim)
  have hFxlim : Tendsto (fun s => Fx (ξ s) s) (𝓝 s₀) (𝓝 (Fx x₀ s₀)) :=
    hcont.tendsto.comp (hξlim.prodMk_nhds tendsto_id)
  have hFne : ∀ᶠ s in 𝓝 s₀, Fx (ξ s) s ≠ 0 := hFxlim.eventually_ne hne
  rw [hasDerivAt_iff_tendsto_slope] at ha ⊢
  have hlim : Tendsto (fun s => -(slope (fun s => F x₀ s) s₀ s) / Fx (ξ s) s) (𝓝[≠] s₀)
      (𝓝 (-a / Fx x₀ s₀)) :=
    ha.neg.div (hFxlim.mono_left nhdsWithin_le_nhds) hne
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hξ, nhdsWithin_le_nhds hFne, nhdsWithin_le_nhds heq,
    self_mem_nhdsWithin] with s hs hne' heqs hs₀
  have hsne : s - s₀ ≠ 0 := sub_ne_zero.2 hs₀
  rw [slope_def_field, slope_def_field]
  have h2 := hs.2
  rw [heqs] at h2
  field_simp
  linarith [h2]

end MathlibExt.Analysis.Calculus
