/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.Convex.GradientDescent

/-!
# Best uniform approximation of an absolute-value corner with a derivative bound

The derivative is allowed to vary with a prescribed Lipschitz constant. Integrating a clipped
linear slope and translating the result vertically gives an optimal approximant on a symmetric
interval. Two endpoint estimates force every optimal approximant to agree on a central interval.
-/

public section

open Set Filter MeasureTheory intervalIntegral
open scoped NNReal RealInnerProductSpace

namespace MathlibExt.CornerSmoothing

private lemma model {K : ℝ≥0} {g : ℝ → ℝ} (hd : Differentiable ℝ g)
    (hl : LipschitzWith K (deriv g)) (x y : ℝ) :
    g y ≤ g x + deriv g x * (y-x) + K/2*(y-x)^2 := by
  have eq : gradient g = deriv g := funext fun _ ↦ gradient_eq_deriv'
  have H := MetaMathlibExt.gradientDescent_descent_lemma K.coe_nonneg hd (eq ▸ hl) x (y-x)
  simpa only [show x + (y-x) = y by ring, gradient_eq_deriv', Real.inner_apply,
    Real.norm_eq_abs, sq_abs] using H

private def clip (r x : ℝ) := max (-r) (min r x)

private lemma clip_lip (r : ℝ) : LipschitzWith 1 (clip r) := by
  change LipschitzWith 1 (fun x : ℝ ↦ max (-r) (min r x))
  simpa only [id_eq, zero_le, max_eq_right] using (LipschitzWith.const (α := ℝ) (-r)).max
    ((LipschitzWith.const (α := ℝ) r).min LipschitzWith.id)

private noncomputable def prim (K r x : ℝ) := ∫ t in 0..x, K * clip r t

private lemma prim_der (K r x : ℝ) : HasDerivAt (prim K r) (K*clip r x) x :=
  (((clip_lip r).continuous.const_mul K).integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma prim_inside {r x : ℝ} (hx : |x| ≤ r) (K : ℝ) : prim K r x = K/2*x^2 := by
  obtain ⟨xl,xh⟩ := abs_le.mp hx
  have hr := (abs_nonneg x).trans hx
  have I : uIcc 0 x ⊆ Icc (-r) r := by
    apply uIcc_subset_Icc <;> simp_all
  unfold prim
  calc
    _ = ∫ t in 0..x, K*t := integral_congr fun t ht ↦ by
      obtain ⟨a,b⟩ := I ht; simp [clip, min_eq_right b, max_eq_right a]
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

private lemma prim_even (K r x : ℝ) (hr : 0 ≤ r) : prim K r (-x) = prim K r x := by
  have odd (t : ℝ) : clip r (-t) = -clip r t := by unfold clip; grind
  unfold prim; rw [integral_symm (a := -x) (b := 0)]
  have I := integral_comp_neg (a := 0) (b := x) (fun t ↦ K*clip r t)
  simp only [neg_zero] at I; rw [← I]
  simp only [odd, mul_neg, intervalIntegral.integral_neg, neg_neg]

private lemma prim_above {r x : ℝ} (hr : 0 ≤ r) (hx : r ≤ x) (K : ℝ) :
    prim K r x = K/2*r^2 + (x-r)*(K*r) := by
  have cont := (clip_lip r).continuous.const_mul K
  have I : (∫ t in r..x, K*clip r t) = (x-r)*(K*r) := by
    calc
      _ = ∫ _ in r..x, K*r := integral_congr fun t ht ↦ by
        rw [uIcc_of_le hx] at ht
        simp [clip, min_eq_left ht.1, max_eq_right (by linarith : -r ≤ r)]
      _ = _ := by simp; ring
  have H := integral_add_adjacent_intervals (cont.intervalIntegrable (μ := volume) 0 r)
    (cont.intervalIntegrable r x)
  rw [prim, ← H, I, ← prim, prim_inside (le_of_eq (abs_of_nonneg hr))]

private lemma witness {K : ℝ≥0} {r : ℝ} (hr : 0 ≤ r) (sat : K * r ≤ 1) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ LipschitzWith K (deriv g) ∧
      ∀ x : ℝ, (|x| ≤ r ∨ K*r = 1) → |g x - (|x|)| ≤ (2*r-K*r^2)/4 := by
  let e := (2*r-K*r^2)/4
  let g := fun x ↦ prim K r x + e
  have D (x : ℝ) : HasDerivAt g (K*clip r x) x := (prim_der K r x).add_const e
  refine ⟨g, fun x ↦ (D x).differentiableAt, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul; intro x y; rw [(D x).deriv, (D y).deriv]
    simpa only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg K.coe_nonneg, NNReal.coe_one,
      one_mul] using
      mul_le_mul_of_nonneg_left ((clip_lip r).dist_le_mul x y) K.coe_nonneg
  · intro x hx
    have eq : prim K r x = prim K r |x| := by
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, prim_even _ _ _ hr]
    dsimp [g]; rw [eq]; apply abs_le.mpr
    by_cases h : |x| ≤ r
    · rw [prim_inside (by simpa only [abs_abs] using h)]
      dsimp [e]
      have ht := abs_nonneg x
      have h1 := mul_le_mul_of_nonneg_left h K.coe_nonneg
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-K*(r+|x|) by linarith)]
      · nlinarith [mul_nonneg ht (show 0 ≤ 2-K*|x| by linarith)]
    · rw [prim_above hr (le_of_not_ge h)]
      have hs := hx.resolve_left h
      dsimp [e]; constructor <;> nlinarith [congrArg (fun y : ℝ ↦ y*r) hs,
        congrArg (fun y : ℝ ↦ y*|x|) hs]

private lemma lower {K : ℝ≥0} {r e : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} (hd : Differentiable ℝ g)
    (hl : LipschitzWith K (deriv g)) (h : ∀ x : ℝ, |x| ≤ r → |g x - (|x|)| ≤ e) :
    (2*r-K*r^2)/4 ≤ e := by
  have h0 := abs_le.mp (h 0 (by simpa only [abs_zero] using hr))
  have hp := abs_le.mp (h r (abs_of_nonneg hr).le)
  have hn := abs_le.mp (h (-r) (by rw [abs_neg, abs_of_nonneg hr]))
  simp only [abs_zero, sub_zero] at h0
  simp only [abs_neg, abs_of_nonneg hr] at hp hn
  have M := model hd hl 0 r; have N := model hd hl 0 (-r)
  simp only [sub_zero] at M N; nlinarith [h0.2, hp.1, hn.1]

/-- **The best corner-smoothing error on a symmetric interval has two curvature regimes.**
Let $K>0$, $R\ge0$ and $r=\min(R,1/K)$. Among differentiable real functions on the line
whose derivatives are $K$-Lipschitz, the least uniform error for approximating $|x|$ on
$[-R,R]$ is $(2r-Kr^2)/4$. In particular the least error stops increasing once $R\ge1/K$.

Source: proved here. -/
theorem least_interval_error (K : ℝ≥0) (hK : 0 < K) (R : ℝ) (hR : 0 ≤ R) :
    let r := min R (1/(K : ℝ))
    IsLeast {e : ℝ | ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ LipschitzWith K (deriv g) ∧
      ∀ x : ℝ, |x| ≤ R → |g x - (|x|)| ≤ e} ((2*r-K*r^2)/4) := by
  let r := min R (1/(K : ℝ))
  have hk : 0 < (K : ℝ) := hK
  have hr : 0 ≤ r := le_min hR (by positivity)
  have sat : (K : ℝ)*r ≤ 1 := by
    calc _ ≤ (K : ℝ)*(1/K) := mul_le_mul_of_nonneg_left (min_le_right ..) K.coe_nonneg
         _ = 1 := by field_simp
  obtain ⟨g, hd, hl, band⟩ := witness hr sat
  refine ⟨⟨g, hd, hl, fun x hx ↦ band x ?_⟩, ?_⟩
  · rcases le_total R (1/(K : ℝ)) with h | h
    · exact Or.inl (by simpa [r, min_eq_left h] using hx)
    · right; dsimp only [r]; rw [min_eq_right h]; field_simp
  · rintro e ⟨g, hd, hl, band⟩
    exact lower hr hd hl fun x hx ↦ band x (hx.trans (min_le_left ..))

/-- **On the entire real line the exact corner-smoothing error is one quarter over curvature.**
Given $K>0$, there is a differentiable function with $K$-Lipschitz derivative within $1/(4K)$
of $|x|$ for every real $x$. No such function can have a smaller uniform error.

Source: proved here. -/
theorem least_global_error (K : ℝ≥0) (hK : 0 < K) :
    IsLeast {e : ℝ | ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ LipschitzWith K (deriv g) ∧
      ∀ x : ℝ, |g x - (|x|)| ≤ e} (1/(4*K)) := by
  have hk : 0 < (K : ℝ) := hK
  let r := 1/(K : ℝ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have sat : (K : ℝ)*r = 1 := by dsimp [r]; field_simp
  have val : (2*r-K*r^2)/4 = 1/(4*K) := by dsimp [r]; field_simp; ring
  rw [← val]; obtain ⟨g, hd, hl, band⟩ := witness hr sat.le
  refine ⟨⟨g, hd, hl, fun x ↦ band x (Or.inr sat)⟩, ?_⟩
  rintro e ⟨f, df, lf, hf⟩; exact lower hr df lf fun x _ ↦ hf x

/-- **Every approximant attaining the three-point error bound is quadratic on the core.**
Fix $r>0$ and put $e=(2r-Kr^2)/4$. Suppose $g$ is differentiable on the line, its derivative
is $K$-Lipschitz, and the errors at $-r,0,r$ in approximating $|x|$ are all at most $e$.
Then $g(x)=e+Kx^2/2$ throughout $[-r,r]$. No error hypothesis at other points is needed.

Source: proved here. -/
theorem rigidity_of_three_contacts {K : ℝ≥0} {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hd : Differentiable ℝ g) (hl : LipschitzWith K (deriv g)) :
    let e := (2*r-K*r^2)/4
    |g 0| ≤ e → |g r-r| ≤ e → |g (-r)-r| ≤ e → ∀ x : ℝ, |x| ≤ r → g x = e+K/2*x^2 := by
  dsimp only; intro h0 hp hn x hx
  obtain ⟨_, zmax⟩ := abs_le.mp h0
  obtain ⟨rp,_⟩ := abs_le.mp hp; obtain ⟨rn,_⟩ := abs_le.mp hn
  have M := model hd hl 0 r; have N := model hd hl 0 (-r); simp only [sub_zero] at M N
  have flat : deriv g 0*r = 0 := by nlinarith
  have dz : deriv g 0 = 0 := (mul_eq_zero.mp flat).resolve_right hr.ne'
  apply le_antisymm
  · have H := model hd hl 0 x; rw [dz, zero_mul, add_zero, sub_zero] at H; linarith
  · obtain ⟨lo,hi⟩ := abs_le.mp hx
    have P := model hd hl x r; have Q := model hd hl x (-r)
    have bp := mul_le_mul_of_nonneg_left (show r-(2*r-K*r^2)/4 ≤ g x +
        deriv g x*(r-x)+K/2*(r-x)^2 by linarith) (show 0 ≤ r+x by linarith)
    have bn := mul_le_mul_of_nonneg_left (show r-(2*r-K*r^2)/4 ≤ g x +
        deriv g x*(-r-x)+K/2*(-r-x)^2 by linarith) (sub_nonneg.mpr hi)
    apply le_of_mul_le_mul_left (a := 2*r) _ (by positivity)
    nlinarith only [bp,bn]

end MathlibExt.CornerSmoothing
