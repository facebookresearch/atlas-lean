/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.ExponentialTailStrip
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Lower half-plane decay for a one-sided exponential tail

For a Lebesgue measurable input that vanishes on $x \le 0$ and is bounded in modulus by
$C e^{-bx}$ on $x \ge 0$, with $C > 0$ and real $a < b$, the normalized Fourier–Laplace
transform is holomorphic below height $a$ and vanishes at infinity in every closed half-plane
strictly below that height.
-/

namespace MathlibExt.Analysis.Fourier

open MeasureTheory Filter Topology Set

private lemma norm_fourierLaplace_le_of_oneSided {u : ℝ → ℂ} {b C : ℝ}
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖u x‖ ≤ C * Real.exp (-b * x))
    (hzero : ∀ x : ℝ, x ≤ 0 → u x = 0) {z : ℂ} (hz : z.im < b) :
    ‖Fourier.fourierLaplace u (z / (2 * Real.pi))‖ ≤ C / (b - z.im) := by
  have h := sub_neg.mpr hz
  unfold Fourier.fourierLaplace
  refine (norm_integral_le_of_norm_le
    (((integrableOn_exp_mul_Ioi h 0).integrable_indicator measurableSet_Ioi).const_mul C)
    (Eventually.of_forall fun x => ?_)).trans_eq ?_
  · rcases le_or_gt x 0 with hx | hx
    · simp [hzero x hx, indicator_of_notMem (show x ∉ Ioi 0 from not_lt.mpr hx)]
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have he : -2 * (Real.pi : ℂ) * Complex.I * x * (z / (2 * Real.pi)) =
        -(Complex.I * x * z) := by field_simp
    rw [indicator_of_mem (show x ∈ Ioi 0 from hx), norm_mul, Complex.norm_exp, he]
    refine (mul_le_mul_of_nonneg_right (hpos x hx.le) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    simp [Complex.mul_re, Complex.mul_im]
    ring
  · rw [integral_const_mul, integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi h,
      mul_zero, Real.exp_zero, ← neg_sub b z.im, neg_div_neg_eq, ← mul_div_assoc, mul_one]

/-- **Lower half-plane decay for a one-sided exponential tail.** Let $u : \mathbb R \to \mathbb C$
be Lebesgue measurable, with $a < b$ real and $C > 0$. Suppose $|u(x)| \le C e^{-ax}$ for
$x \le 0$ and $|u(x)| \le C e^{-bx}$ for $x \ge 0$, and $u(x) = 0$ for $x \le 0$ (so the
left bound is redundant). Then $F(z) = (2\pi)^{-1}\int_{\mathbb R} u(x)e^{-ixz}\,dx$ converges
absolutely and is holomorphic for $\operatorname{Im}z < a$. For every $\varepsilon > 0$,
$F(z) \to 0$ as $|z| \to \infty$ with $\operatorname{Im}z \le a - \varepsilon$, including
escape to arbitrarily negative heights.

Source: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot
of 7 June 2021 (PDF © 2026), Appendix 5.2.B, introduction (b), (5.2.B.3) with (5.2.B.1)–(5.2.B.2),
pp. 191–192. This is the stated sufficient half-plane, not a maximal domain of extension.
Ivrii states the half-plane convergence, holomorphy and decay. The bound used above far down
the half-plane is an independent estimate, not a quantitative rate attributed to the text. -/
public theorem lower_half_plane_decay_of_one_sided_exponential_tail {u : ℝ → ℂ}
    (hu : AEStronglyMeasurable u volume) {a b C : ℝ} (hab : a < b) (hC : 0 < C)
    (_hneg : ∀ x : ℝ, x ≤ 0 → ‖u x‖ ≤ C * Real.exp (-a * x))
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖u x‖ ≤ C * Real.exp (-b * x))
    (hzero : ∀ x : ℝ, x ≤ 0 → u x = 0) :
    let F : ℂ → ℂ := fun z =>
      (2 * Real.pi : ℂ)⁻¹ * Fourier.fourierLaplace u (z / (2 * Real.pi))
    (∀ z : ℂ, z.im < a → Integrable (fun x : ℝ => u x * Complex.exp (-(Complex.I * x * z)))) ∧
      DifferentiableOn ℂ F {z : ℂ | z.im < a} ∧
      ∀ ε : ℝ, 0 < ε → Tendsto F (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≤ a - ε}) (𝓝 0) := by
  intro F
  have strip (t : ℝ) (ht : t < b) :=
    ExponentialTailStripWanted.holomorphy_and_decay_between_exponential_tail_rates hu ht hC
      (fun x hx => by rw [hzero x hx, norm_zero]; positivity) hpos
  refine ⟨fun z hz => (strip (z.im - 1) (by linarith)).1 z (by linarith) (hz.trans hab),
    ?_, fun ε hε => ?_⟩
  · intro z hz
    change z.im < a at hz
    have hd := (strip (z.im - 1) (by linarith)).2.1
    exact (hd.differentiableAt (((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds
        ⟨sub_lt_self _ zero_lt_one, hz.trans hab⟩)).differentiableWithinAt
  rw [Metric.tendsto_nhds]
  intro η hη
  let D := ‖(2 * Real.pi : ℂ)⁻¹‖ * C
  let y := min a (b - D / η)
  have hya : y ≤ a := min_le_left _ _
  have hband := (strip (y - (b - a)) (by linarith)).2.2 (b - a) (sub_pos.mpr hab) (by linarith)
  have hsmall := Metric.tendsto_nhds.mp hband η hη
  rw [eventually_inf_principal] at hsmall ⊢
  filter_upwards [hsmall] with z hz hza
  change z.im ≤ a - ε at hza
  rcases le_or_gt y z.im with hy | hy
  · exact hz ⟨by linarith, by linarith⟩
  unfold F
  rw [dist_zero_right, norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_fourierLaplace_le_of_oneSided hpos hzero
    (z := z) (by linarith)) (norm_nonneg _)).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by linarith), mul_comm η]
  have hyb : y ≤ b - D / η := min_le_right _ _
  exact (div_lt_iff₀ hη).mp (show D / η < b - z.im by linarith)

end MathlibExt.Analysis.Fourier
