/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.DeltaDomain
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace DeltaDomainTest

open Complex Filter Topology Real

/-- The page's condition $w\notin[1,\infty)$ says that $1-w$ lies in Mathlib's slit plane. -/
theorem notMem_ray_iff (w : ℂ) : w ∉ ((↑) : ℝ → ℂ) '' Set.Ici 1 ↔ 1 - w ∈ slitPlane := by
  rw [mem_slitPlane_iff, sub_re, one_re, sub_im, one_im]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h ⟨w.re, by simp only [Set.mem_Ici]; linarith [hc.1],
      Complex.ext (by simp) (by simp; linarith [hc.2])⟩
  · rintro h ⟨t, ht, rfl⟩
    simp only [Set.mem_Ici] at ht
    simp only [ofReal_re, ofReal_im, sub_zero, ne_eq, not_true_eq_false, or_false] at h
    linarith

/-- The apex $1$ is not in any $D_{R,\theta}$. -/
theorem one_notMem_deltaDomain (R θ : ℝ) : (1 : ℂ) ∉ deltaDomain R θ := fun h =>
  h.1 ⟨1, Set.mem_Ici.mpr le_rfl, by simp⟩

/-- The origin lies in $D_{R,\theta}$ when $R>0$ and $\theta<\pi$. -/
theorem zero_mem_deltaDomain {R θ : ℝ} (hR : 0 < R) (hθ : θ < π) :
    (0 : ℂ) ∈ deltaDomain R θ := by
  refine ⟨?_, by simpa using hR, by simpa using hθ⟩
  rintro ⟨t, ht, h⟩
  have := congrArg Complex.re h
  simp only [ofReal_re, zero_re] at this
  simp only [Set.mem_Ici] at ht
  linarith

/-- Every $D_{R,\theta}$ is open. -/
theorem isOpen_deltaDomain (R θ : ℝ) : IsOpen (deltaDomain R θ) := by
  have hS : IsOpen {w : ℂ | 1 - w ∈ slitPlane} :=
    isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
  have hc : ContinuousOn (fun w : ℂ => |(log (1 - w)).im|) {w : ℂ | 1 - w ∈ slitPlane} := by
    intro w hw
    have h1 : ContinuousAt (fun w : ℂ => arg (1 - w)) w :=
      (continuousAt_arg hw).comp (f := fun w : ℂ => 1 - w)
        (continuous_const.sub continuous_id).continuousAt
    simp only [log_im]
    exact h1.abs.continuousWithinAt
  have h1 := hc.isOpen_inter_preimage hS (isOpen_Iio (a := π - θ))
  have h2 : IsOpen {w : ℂ | ‖w‖ < R} := isOpen_lt continuous_norm continuous_const
  convert h1.inter h2 using 1
  ext w
  simp only [deltaDomain, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio,
    notMem_ray_iff]
  tauto

/-- The page's equivalent description: for $\theta>0$, $D_{R,\theta}$ is the set of $w\ne 1$ with
$|w|<R$ and $|\arg(w-1)|>\theta$, for the principal argument. -/
theorem mem_deltaDomain_iff_arg {R θ : ℝ} (hθ : 0 < θ) (w : ℂ) :
    w ∈ deltaDomain R θ ↔ w ≠ 1 ∧ ‖w‖ < R ∧ θ < |arg (w - 1)| := by
  have key : (w ∉ ((↑) : ℝ → ℂ) '' Set.Ici 1 ∧ |arg (1 - w)| < π - θ) ↔
      (w ≠ 1 ∧ θ < |arg (w - 1)|) := by
    have hneg : 1 - w = -(w - 1) := by ring
    rw [hneg]
    set z := w - 1 with hz
    have hw : w = z + 1 := by rw [hz]; ring
    have hrayz : w ∈ ((↑) : ℝ → ℂ) '' Set.Ici 1 ↔ z.im = 0 ∧ 0 ≤ z.re := by
      constructor
      · rintro ⟨t, ht, htw⟩
        simp only [Set.mem_Ici] at ht
        rw [hz, ← htw]
        simp only [sub_im, ofReal_im, one_im, sub_self, sub_re, ofReal_re, one_re, true_and]
        linarith
      · rintro ⟨h1, h2⟩
        refine ⟨z.re + 1, by simp only [Set.mem_Ici]; linarith, ?_⟩
        rw [hw]
        apply Complex.ext <;> simp [h1]
    have hone : w = 1 ↔ z = 0 := by
      rw [hz, sub_eq_zero]
    rw [hrayz, Ne, hone]
    rcases lt_trichotomy z.im 0 with him | him | him
    · have ha : arg z < 0 := arg_neg_iff.mpr him
      have hb : -π < arg z := neg_pi_lt_arg z
      have hz0 : z ≠ 0 := by intro h; rw [h] at him; simp at him
      rw [arg_neg_eq_arg_add_pi_of_im_neg him, abs_of_pos (by linarith : 0 < arg z + π),
        abs_of_neg ha]
      constructor
      · rintro ⟨-, h⟩; exact ⟨hz0, by linarith⟩
      · rintro ⟨-, h⟩; exact ⟨fun h' => by linarith [h'.1], by linarith⟩
    · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
      rcases lt_trichotomy z.re 0 with hre | hre | hre
      · have hz0 : z ≠ 0 := by intro h; rw [h] at hre; simp at hre
        have h1 : arg (-z) = 0 := by
          rw [hzr, ← ofReal_neg]; exact arg_ofReal_of_nonneg (by linarith)
        have h2 : arg z = π := by rw [hzr]; exact arg_ofReal_of_neg hre
        rw [h1, h2, abs_zero, abs_of_pos pi_pos]
        constructor
        · rintro ⟨-, h⟩; exact ⟨hz0, by linarith⟩
        · rintro ⟨-, h⟩; exact ⟨fun h' => by linarith [h'.2], by linarith⟩
      · have hz0 : z = 0 := Complex.ext (by simp [hre]) (by simp [him])
        simp [hz0]
      · have h2 : arg z = 0 := by rw [hzr]; exact arg_ofReal_of_nonneg hre.le
        rw [h2, abs_zero]
        constructor
        · rintro ⟨h, -⟩; exact absurd ⟨him, hre.le⟩ h
        · rintro ⟨-, h⟩; linarith
    · have ha : 0 < arg z := by
        rcases (arg_nonneg_iff.mpr him.le).lt_or_eq with h | h
        · exact h
        · exfalso
          have := (arg_eq_zero_iff.mp h.symm).2
          linarith
      have hc : arg z < π := by
        refine lt_of_le_of_ne (arg_le_pi z) fun h => ?_
        have := (arg_eq_pi_iff.mp h).2
        linarith
      have hz0 : z ≠ 0 := by intro h; rw [h] at him; simp at him
      rw [arg_neg_eq_arg_sub_pi_of_im_pos him, abs_of_neg (by linarith : arg z - π < 0),
        abs_of_pos ha]
      constructor
      · rintro ⟨-, h⟩; exact ⟨hz0, by linarith⟩
      · rintro ⟨-, h⟩; exact ⟨fun h' => by linarith [h'.1], by linarith⟩
  simp only [deltaDomain, Set.mem_ofPred_eq, log_im]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨k1, k2⟩ := key.mp ⟨h1, h3⟩
    exact ⟨k1, h2, k2⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨k1, k2⟩ := key.mpr ⟨h1, h3⟩
    exact ⟨k1, h2, k2⟩

/-- Every Delta domain at a point is open. -/
theorem IsDeltaDomainAt.isOpen {ξ : ℂ} {U : Set ℂ} (h : IsDeltaDomainAt ξ U) : IsOpen U := by
  obtain ⟨hξ, R, θ, -, -, -, rfl⟩ := h
  exact (Homeomorph.mulLeft₀ ξ hξ).isOpenMap _ (isOpen_deltaDomain R θ)

/-- Every Delta domain at a point contains $0$. -/
theorem IsDeltaDomainAt.zero_mem {ξ : ℂ} {U : Set ℂ} (h : IsDeltaDomainAt ξ U) :
    (0 : ℂ) ∈ U := by
  obtain ⟨-, R, θ, hR, -, hθ', rfl⟩ := h
  exact ⟨0, zero_mem_deltaDomain (by linarith) (by linarith [pi_pos]), mul_zero ξ⟩

/-- There is no Delta domain at $0$, so no function is Delta-analytic at $0$. -/
theorem not_isDeltaAnalyticAt_zero (f : ℂ → ℂ) : ¬ IsDeltaAnalyticAt f 0 := by
  rintro ⟨U, ⟨h0, -⟩, -⟩
  exact h0 rfl

/-- The function $z\mapsto(1-z)^{-1}$ is Delta-analytic at $1$. -/
example : IsDeltaAnalyticAt (fun z => (1 - z)⁻¹) 1 := by
  refine ⟨deltaDomain 2 (π / 4),
    ⟨one_ne_zero, 2, π / 4, by norm_num, by positivity, by linarith [pi_pos], by simp⟩, ?_⟩
  intro z hz
  have hz1 : (1 : ℂ) - z ≠ 0 := fun h =>
    one_notMem_deltaDomain 2 (π / 4) (by rw [sub_eq_zero] at h; rwa [h])
  exact (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv hz1).differentiableWithinAt

/-- For example, the polynomial function $z\mapsto z^2+3z$ is Delta-analytic at every nonzero
point. -/
example (ξ : ℂ) (hξ : ξ ≠ 0) : IsDeltaAnalyticAt (fun z => z ^ 2 + 3 * z) ξ :=
  ⟨_, ⟨hξ, 2, π / 4, by norm_num, by positivity, by linarith [pi_pos], rfl⟩,
    (by fun_prop : Differentiable ℂ fun z : ℂ => z ^ 2 + 3 * z).differentiableOn⟩

/-- The germ at $0$ of a Delta-analytic function is Delta-analytic. -/
theorem isDeltaAnalyticGermAt_coe {f : ℂ → ℂ} {ξ : ℂ} (h : IsDeltaAnalyticAt f ξ) :
    IsDeltaAnalyticGermAt (f : Germ (𝓝 (0 : ℂ)) ℂ) ξ := by
  obtain ⟨U, hU, hf⟩ := h
  exact ⟨U, hU, f, hf, rfl⟩

/-- A germ is Delta-analytic exactly when some Delta-analytic function has it as germ at $0$. -/
example (γ : Germ (𝓝 (0 : ℂ)) ℂ) (ξ : ℂ) :
    IsDeltaAnalyticGermAt γ ξ ↔ ∃ g : ℂ → ℂ, IsDeltaAnalyticAt g ξ ∧ (g : Germ (𝓝 (0 : ℂ)) ℂ) = γ :=
  ⟨fun ⟨U, hU, g, hg, h⟩ => ⟨g, ⟨U, hU, hg⟩, h⟩, fun ⟨g, ⟨U, hU, hg⟩, h⟩ => ⟨U, hU, g, hg, h⟩⟩

/-- Functions that agree near $0$ have the same germ, so the germ condition is the same. -/
example {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 0] g) (ξ : ℂ) :
    IsDeltaAnalyticGermAt (f : Germ (𝓝 (0 : ℂ)) ℂ) ξ ↔
      IsDeltaAnalyticGermAt (g : Germ (𝓝 (0 : ℂ)) ℂ) ξ := by
  rw [Germ.coe_eq.mpr hfg]

end DeltaDomainTest
