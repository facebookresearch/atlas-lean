/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith

/-! # Prescribing a value and slope for a globally nonnegative function -/

public section

open Set Real intervalIntegral

namespace Real

private abbrev realizable (ω : ℝ → ℝ) (u d : ℝ) :=
  ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ (∀ x, 0 ≤ f x) ∧ f 0 = u ∧ deriv f 0 = d ∧
    ∀ x y, |deriv f x - deriv f y| ≤ ω |x - y|

private lemma reflect_jet {ω : ℝ → ℝ} {u d : ℝ} (H : realizable ω u d) : realizable ω u (-d) := by
  obtain ⟨f,hf,hpos,h₀,hd,hm⟩ := H
  let g (x : ℝ) := f (-x)
  have hg (x : ℝ) : HasDerivAt g (-deriv f (-x)) x := by
    simpa [g, Function.comp_def] using ((hf (-x)).hasDerivAt.comp x (hasDerivAt_neg x))
  refine ⟨g, fun x => (hg x).differentiableAt, fun x => hpos (-x), by simpa [g] using h₀,
    by simpa [hd] using (hg 0).deriv, fun x y => ?_⟩
  rw [(hg x).deriv, (hg y).deriv, neg_sub_neg, abs_sub_comm]
  simpa only [neg_sub_neg, abs_sub_comm y x] using hm (-x) (-y)

private lemma modulus_sub {ω : ℝ → ℝ} (hm : MonotoneOn ω (Ici 0))
    (hs : ∀ x ≥ 0, ∀ y ≥ 0, ω (x + y) ≤ ω x + ω y) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |ω x - ω y| ≤ ω |x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx (le_of_not_ge h)
  have e := hs (x-y) (sub_nonneg.mpr h) y hy
  rw [sub_add_cancel] at e
  rw [abs_of_nonneg (sub_nonneg.mpr (hm hy hx h)), abs_of_nonneg (sub_nonneg.mpr h)]
  linarith

private lemma positive_slope {ω : ℝ → ℝ} (h₀ : ω 0 = 0) (hc : ContinuousOn ω (Ici 0))
    (hm : MonotoneOn ω (Ici 0)) (hs : ∀ x ≥ 0, ∀ y ≥ 0, ω (x + y) ≤ ω x + ω y)
    {u d : ℝ} (hd : 0 ≤ d) : realizable ω u d ↔ ∀ r ≥ 0, d*r - (∫ t in 0..r, ω t) ≤ u := by
  let W (x : ℝ) := ω (max x 0)
  have hw : Continuous W := hc.comp_continuous (continuous_id.max continuous_const)
    (fun x => le_max_right x 0)
  let A (x : ℝ) := ∫ t in 0..x, W t
  have da (x : ℝ) : HasDerivAt A (W x) x := (hw.integral_hasStrictDerivAt 0 x).hasDerivAt
  have eq₁ (r : ℝ) (hr : 0 ≤ r) : A r = ∫ t in 0..r, ω t := by
    apply integral_congr; intro t ht; rw [uIcc_of_le hr] at ht; simp [W, ht.1]
  have eq₂ (r : ℝ) (hr : r ≤ 0) : A r = 0 := by
    calc A r = ∫ _ in (0:ℝ)..r, (0:ℝ) := by
           apply integral_congr; intro t ht; rw [uIcc_of_ge hr] at ht; simp [W, ht.2, h₀]
         _ = 0 := by simp
  constructor
  · rintro ⟨f, hf, hp, e₀, ed, H⟩
    let G (r : ℝ) := f (-r) + d*r - A r
    have dg (r : ℝ) : HasDerivAt G (-deriv f (-r) + d - W r) r := by
      simpa [G, Function.comp_def] using (((hf (-r)).hasDerivAt.comp r (hasDerivAt_neg r)).fun_add
        ((hasDerivAt_id' r).const_mul d)).fun_sub (da r)
    have diff : Differentiable ℝ G := fun x => (dg x).differentiableAt
    have anti : AntitoneOn G (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
      diff.continuous.continuousOn diff.differentiableOn (fun r hr => by
        have hr' : 0 ≤ r := interior_subset hr
        have hb := (abs_sub_le_iff.mp (H 0 (-r))).1
        rw [(dg r).deriv]; simp [W, max_eq_left hr', ed, abs_of_nonneg hr'] at hb ⊢; linarith)
    intro r hr
    have h := anti (show 0 ∈ Ici (0:ℝ) from le_rfl) hr hr
    simp [G, A, e₀] at h
    have e := eq₁ r hr; dsimp only [A] at e; linarith [hp (-r)]
  · intro H
    let f (x : ℝ) := u + d*x + A (-x)
    have df (x : ℝ) : HasDerivAt f (d - W (-x)) x := by
      simpa [f, Function.comp_def, sub_eq_add_neg] using
        ((((hasDerivAt_id' x).const_mul d).const_add u).fun_add
          ((da (-x)).comp x (hasDerivAt_neg x)))
    refine ⟨f, fun x => (df x).differentiableAt, fun x => ?_, by simp [f,A],
      by rw [(df 0).deriv]; simp [W,h₀], fun x y => ?_⟩
    · dsimp only [f]; by_cases hx : 0 ≤ x
      · rw [eq₂ _ (neg_nonpos.mpr hx)]; have hu := H 0 le_rfl; simp at hu
        linarith [mul_nonneg hd hx]
      · have hneg : 0 ≤ -x := by linarith
        rw [eq₁ _ hneg]; linarith [H (-x) hneg]
    · rw [(df x).deriv, (df y).deriv, sub_sub_sub_cancel_left, abs_sub_comm]
      apply (modulus_sub hm hs (le_max_right (-x) 0) (le_max_right (-y) 0)).trans
      apply hm (abs_nonneg _) (abs_nonneg _)
      simpa only [neg_sub_neg, abs_sub_comm y x] using abs_max_sub_max_le_abs (-x) (-y) 0

/-- **Prescribing a nonnegative function's value and slope under a derivative modulus.** Let
$\omega:[0,\infty)\to\mathbb R$ be continuous, nondecreasing and subadditive with $\omega(0)=0$.
There is a differentiable $f:\mathbb R\to[0,\infty)$ with $f(0)=u$, $f'(0)=d$ and
$|f'(x)-f'(y)|\le\omega(|x-y|)$ for every $x,y$ if and only if
$|d|r-\int_0^r\omega(t)\,dt\le u$ for every $r\ge0$.

Source: proved here. -/
theorem exists_nonneg_deriv_modulus_iff {ω : ℝ → ℝ} (h₀ : ω 0 = 0)
    (hc : ContinuousOn ω (Ici 0)) (hm : MonotoneOn ω (Ici 0))
    (hs : ∀ x ≥ 0, ∀ y ≥ 0, ω (x + y) ≤ ω x + ω y) (u d : ℝ) :
    (∃ f : ℝ → ℝ, Differentiable ℝ f ∧ (∀ x, 0 ≤ f x) ∧ f 0 = u ∧ deriv f 0 = d ∧
      ∀ x y, |deriv f x - deriv f y| ≤ ω |x - y|) ↔
      ∀ r ≥ 0, |d| * r - (∫ t in 0..r, ω t) ≤ u := by
  rcases le_or_gt 0 d with hd | hd
  · rw [abs_of_nonneg hd]; exact positive_slope h₀ hc hm hs hd
  · rw [abs_of_neg hd]; refine Iff.trans ?_ (positive_slope h₀ hc hm hs (neg_nonneg.mpr hd.le))
    exact ⟨reflect_jet, fun H => by simpa only [neg_neg] using reflect_jet H⟩

private lemma window_le_at_slope {ω : ℝ → ℝ} (hc : Continuous ω)
    (hm : MonotoneOn ω (Ici 0)) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    ω t * r - (∫ x in 0..r, ω x) ≤ ω t * t - ∫ x in 0..t, ω x := by
  rcases le_total r t with h | h
  · have e := integral_add_adjacent_intervals (hc.intervalIntegrable 0 r)
      (hc.intervalIntegrable r t) (μ := MeasureTheory.volume)
    have b := integral_mono_on (μ := MeasureTheory.volume) h (hc.intervalIntegrable r t)
      (intervalIntegrable_const (c := ω t)) (fun x hx => hm (hr.trans hx.1) ht hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at b; linarith
  · have e := integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
      (hc.intervalIntegrable t r) (μ := MeasureTheory.volume)
    have b := integral_mono_on (μ := MeasureTheory.volume) h
      (intervalIntegrable_const (c := ω t)) (hc.intervalIntegrable t r)
      (fun x hx => hm ht (ht.trans hx.1) hx.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at b; linarith

/-- **Least height for a prescribed slope with Hölder derivative.** Fix $0<\alpha\le1$ and
$K>0$. There is a differentiable $f:\mathbb R\to[0,\infty)$ with $f(0)=u$, $f'(0)=d$ and
$|f'(x)-f'(y)|\le K|x-y|^\alpha$ for every $x,y$ if and only if
$u\ge \dfrac{\alpha}{1+\alpha}|d|(|d|/K)^{1/\alpha}$.

Source: proved here. -/
theorem exists_nonneg_deriv_holder_iff {α K : ℝ} (hα : 0 < α) (ha : α ≤ 1) (hK : 0 < K)
    (u d : ℝ) :
    (∃ f : ℝ → ℝ, Differentiable ℝ f ∧ (∀ x, 0 ≤ f x) ∧ f 0 = u ∧ deriv f 0 = d ∧
      ∀ x y, |deriv f x - deriv f y| ≤ K * |x - y| ^ α) ↔
      α / (1 + α) * |d| * (|d| / K) ^ α⁻¹ ≤ u := by
  let ω (x : ℝ) := K * x ^ α
  have hc : Continuous ω := continuous_const.mul (continuous_rpow_const hα.le)
  have hm : MonotoneOn ω (Ici 0) := fun x hx y _ hxy =>
    mul_le_mul_of_nonneg_left (rpow_le_rpow hx hxy hα.le) hK.le
  have hs (x : ℝ) (hx : 0 ≤ x) (y : ℝ) (hy : 0 ≤ y) : ω (x+y) ≤ ω x + ω y := by
    dsimp only [ω]; rw [← mul_add]; exact mul_le_mul_of_nonneg_left
      (rpow_add_le_add_rpow hx hy hα.le ha) hK.le
  rw [exists_nonneg_deriv_modulus_iff (ω := ω) (by simp [ω, zero_rpow hα.ne'])
    hc.continuousOn hm hs]
  let t := (|d| / K) ^ α⁻¹
  have ht : 0 ≤ t := rpow_nonneg (div_nonneg (abs_nonneg d) hK.le) _
  have hwt : ω t = |d| := by
    dsimp only [ω, t]; rw [rpow_inv_rpow (div_nonneg (abs_nonneg _) hK.le) hα.ne']
    field_simp
  have eval : |d| * t - (∫ x in 0..t, ω x) = α / (1 + α) * |d| * t := by
    dsimp only [ω]; rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      zero_rpow (show α + 1 ≠ 0 by linarith), sub_zero, rpow_add_one' ht (by linarith)]
    change K * t ^ α = |d| at hwt
    rw [← hwt]; field_simp; ring
  constructor
  · intro H; exact eval ▸ H t ht
  · intro H r hr; have e := window_le_at_slope hc hm ht hr
    rw [hwt, eval] at e; exact e.trans H

end Real
