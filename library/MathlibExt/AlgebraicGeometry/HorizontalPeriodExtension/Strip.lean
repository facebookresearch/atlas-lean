/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A maximum principle on a periodic strip

For a nonnegative weight we assume strict subharmonicity of its logarithm
only where the weight is positive. Multiplication by the exponential of an
affine function of height does not change this property.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

local notation "lap" => Laplacian.laplacian
local notation "π₁" => Function.Periodic.qParam 1

/-- The exponential parameter for period one has period one by `Complex.exp_periodic`. -/
theorem q_periodic : Function.Periodic π₁ 1 := by
  intro z
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, mul_add, mul_one]
  exact Complex.exp_periodic _

/-- Subtracting the floor of the real part preserves height and puts the real part in
`[0,1]`, by `Int.fract_nonneg` and `Int.fract_lt_one`. -/
theorem reduce_strip (z : ℂ) :
    (z - (⌊z.re⌋ : ℤ)).re ∈ Set.Icc (0 : ℝ) 1 ∧ (z - (⌊z.re⌋ : ℤ)).im = z.im := by
  simp only [Complex.sub_re, Complex.intCast_re, Complex.sub_im, Complex.intCast_im, sub_zero]
  exact ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, trivial⟩

/-- Integer shifts leave a period-one function unchanged by `Function.Periodic.int_mul`. -/
theorem periodic_shift {F : Type*} {f : ℂ → F} (hp : Function.Periodic f 1) (z : ℂ) (n : ℤ) :
    f (z - n) = f z := by
  simpa [sub_eq_add_neg] using hp.int_mul (-n) z

private theorem strip_max {f : ℂ → ℝ} (hp : Function.Periodic f 1)
    (hc : ∀ t : ℂ, 1 ≤ t.im → ContinuousAt f t) {y : ℝ} (hy : 1 ≤ y) :
    ∃ t : ℂ, t.im ∈ Set.Icc (1 : ℝ) y ∧ ∀ z : ℂ, z.im ∈ Set.Icc (1 : ℝ) y → f z ≤ f t := by
  let S := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) y
  let g := fun a : ℝ × ℝ => (a.1 : ℂ) + a.2 * Complex.I
  have hg : Continuous g := by unfold g; fun_prop
  have he (a : ℝ × ℝ) : (g a).im = a.2 := by simp [g]
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hn : S.Nonempty := ⟨(0, 1), ⟨le_rfl, zero_le_one⟩, le_rfl, hy⟩
  have hd : ContinuousOn (f ∘ g) S := fun a ha =>
    ((hc (g a) (by rw [he]; exact ha.2.1)).comp hg.continuousAt).continuousWithinAt
  obtain ⟨a, ha, hm⟩ := hS.exists_isMaxOn hn hd
  refine ⟨g a, by rw [he]; exact ha.2, fun z hz => ?_⟩
  let v := z - (⌊z.re⌋ : ℤ)
  have hv := reduce_strip z
  have h : (v.re, v.im) ∈ S := ⟨hv.1, hv.2.symm ▸ hz⟩
  have h' : f (g (v.re, v.im)) ≤ f (g a) := hm h
  rw [show g (v.re, v.im) = v from Complex.re_add_im v, periodic_shift hp] at h'
  exact h'

/-- A period-one weight that is continuous and takes values in `[0,1]` at heights at least
one, with real C² logarithm of strictly positive Laplacian at each positive value in this
region. -/
structure StripWeight (f : ℂ → ℝ) : Prop where
  periodic : Function.Periodic f 1
  continuous : ∀ z : ℂ, 1 ≤ z.im → ContinuousAt f z
  range : ∀ z : ℂ, 1 ≤ z.im → f z ∈ Set.Icc (0 : ℝ) 1
  strict : ∀ z : ℂ, 1 ≤ z.im → 0 < f z →
    ContDiffAt ℝ 2 (Real.log ∘ f) z ∧ 0 < lap (Real.log ∘ f) z

/-- Suppose a period-one function is continuous for heights at least one, with strictly
subharmonic C² log wherever positive there and bounded above by one at height one. If it
exceeds `exp(b(y - 1))` at some height `y > 1`, it exceeds this exponential somewhere on each
higher horizontal line. -/
theorem strip_growth {f : ℂ → ℝ} (hp : Function.Periodic f 1)
    (hc : ∀ t : ℂ, 1 ≤ t.im → ContinuousAt f t)
    (hs : ∀ t : ℂ, 1 ≤ t.im → 0 < f t →
      ContDiffAt ℝ 2 (Real.log ∘ f) t ∧ 0 < lap (Real.log ∘ f) t)
    (hb : ∀ t : ℂ, t.im = 1 → f t ≤ 1) {c : ℂ} (hc' : 1 < c.im)
    {b y : ℝ} (h : Real.exp (b * (c.im - 1)) < f c) (hy : c.im < y) :
    ∃ z : ℂ, z.im = y ∧ Real.exp (b * (y - 1)) < f z := by
  let u (z : ℂ) := b * (z.im - 1)
  let g (z : ℂ) := f z / Real.exp (u z)
  have pg : Function.Periodic g 1 := by
    intro t
    simp [g, hp t, u]
  have cg (t : ℂ) (ht : 1 ≤ t.im) : ContinuousAt g t :=
    (hc t ht).div (by unfold u; fun_prop) (Real.exp_pos _).ne'
  obtain ⟨z, hz, hm⟩ := strip_max pg cg (hc'.trans hy).le
  have hn : 1 < g z := lt_of_lt_of_le ((one_lt_div (Real.exp_pos _)).mpr h)
    (hm c ⟨hc'.le, hy.le⟩)
  have hf : Real.exp (u z) < f z := (one_lt_div (Real.exp_pos _)).mp hn
  rcases hz.2.eq_or_lt with he | he
  · exact ⟨z, he, by rwa [← he]⟩
  have hi : 1 < z.im := hz.1.lt_of_ne fun he' => by
    have ht := hb z he'.symm
    simp [u, ← he', ht.not_gt] at hf
  have hf' := (Real.exp_pos _).trans hf
  obtain ⟨d, hd⟩ := hs z hz.1 hf'
  have hu : InnerProductSpace.HarmonicAt u z :=
    ((show AnalyticAt ℂ (fun t => t) z from analyticAt_id).harmonicAt_im.sub
      (InnerProductSpace.harmonicAt_const 1)).const_smul (c := b)
  have hmax : IsLocalMax (Real.log ∘ f - u) z := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (Ioo_mem_nhds hi he),
      (hc z hz.1).eventually (lt_mem_nhds hf')] with t ht ht'
    have hle := Real.log_le_log (div_pos ht' (Real.exp_pos (u t)))
      (hm t ⟨ht.1.le, ht.2.le⟩)
    unfold g at hle
    rwa [Real.log_div ht'.ne' (Real.exp_pos _).ne', Real.log_div hf'.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp] at hle
  have hle := MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple.laplacian_nonpos_of_isLocalMax
    (show ContDiffAt ℝ 2 (Real.log ∘ f - u) z from d.sub hu.1) hmax
  rw [d.laplacian_sub hu.1, hu.2.self_of_nhds, Pi.zero_apply, sub_zero] at hle
  exact (hd.not_ge hle).elim

/-- Suppose a period-one function is continuous for heights at least one, with strictly
subharmonic C² log wherever positive there and bounded above by one at height one. If bounded
above at all sufficiently large heights, it is at most one throughout the region of heights
at least one. -/
theorem strip_bounded {f : ℂ → ℝ} (hp : Function.Periodic f 1)
    (hc : ∀ t : ℂ, 1 ≤ t.im → ContinuousAt f t)
    (hs : ∀ t : ℂ, 1 ≤ t.im → 0 < f t →
      ContDiffAt ℝ 2 (Real.log ∘ f) t ∧ 0 < lap (Real.log ∘ f) t)
    (hb : ∀ t : ℂ, t.im = 1 → f t ≤ 1)
    (hu : ∃ y K : ℝ, ∀ t : ℂ, y ≤ t.im → f t ≤ K) {z : ℂ} (hz : 1 ≤ z.im) :
    f z ≤ 1 := by
  rcases hz.eq_or_lt with he | he
  · exact hb z he.symm
  by_contra! hf
  have hpos := Real.log_pos hf
  let b := Real.log (f z) / (2 * (z.im - 1))
  have hb' : 0 < b := div_pos hpos (by linarith)
  have h : Real.exp (b * (z.im - 1)) < f z := by
    rw [← Real.lt_log_iff_exp_lt (zero_lt_one.trans hf)]
    unfold b
    have : 0 < z.im - 1 := sub_pos.mpr he
    field_simp
    linarith
  obtain ⟨u, K, hu⟩ := hu
  obtain ⟨y, hy⟩ := exists_gt (max (max u z.im) (K / b + 1))
  obtain ⟨hy', hK⟩ := max_lt_iff.mp hy
  obtain ⟨hyu, hyz⟩ := max_lt_iff.mp hy'
  obtain ⟨t, ht, htt⟩ := strip_growth hp hc hs hb he h hyz
  have h₁ := hu t (by rw [ht]; exact hyu.le)
  have h₂ : K < (y - 1) * b := (div_lt_iff₀ hb').mp (by linarith only [hK])
  linarith only [h₁, h₂, htt, Real.add_one_le_exp (b * (y - 1))]

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
