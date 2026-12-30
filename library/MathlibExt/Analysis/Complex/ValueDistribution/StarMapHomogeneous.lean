/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.StarMapPohozaev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Subharmonic star maps of exponential growth

For a subharmonic star map whose height `v` is at most a multiple of `exp (ρ * s)`, `ρ ≥ 0`, on the
whole cylinder, the integrals of `exp (-2 * ρ * s) * (∂ₛ v - ρ * v) ^ 2` over `|s| ≤ N` tend to zero
as `N → ∞`.
-/

public section

open Set MeasureTheory Real Filter Topology Function
open scoped ContDiff

namespace ValueDistribution

attribute [local instance] isFiniteMeasure_cylinder isFiniteMeasure_rect

-- The product rule for primitives of integrable functions, in integrated form.
theorem mul_sub_mul_eq_integral_of_primitive {a b : ℝ} (hab : a ≤ b) {c₁ c₂ g₁ g₂ : ℝ → ℝ}
    (h₁ : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, c₁ y - c₁ x = ∫ t in x..y, g₁ t)
    (hg₁ : IntervalIntegrable g₁ volume a b)
    (h₂ : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, c₂ y - c₂ x = ∫ t in x..y, g₂ t)
    (hg₂ : IntervalIntegrable g₂ volume a b) :
    c₁ b * c₂ b - c₁ a * c₂ a = ∫ t in a..b, (g₁ t * c₂ t + c₁ t * g₂ t) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hau : a ∈ uIcc a b := left_mem_uIcc
  let C : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun c g x ↦ c a + ∫ t in a..x, g t
  have hC {c g : ℝ → ℝ} (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, c y - c x = ∫ t in x..y, g t) :
      ∀ x ∈ Icc a b, C c g x = c x := by
    intro x hx
    simp only [C]
    rw [← h a ha x hx]
    ring
  have hac {c g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) :
      AbsolutelyContinuousOnInterval (C c g) a b := by
    have h1 := hg.absolutelyContinuousOnInterval_intervalIntegral (c := a) hau
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c a) a b :=
      ((LipschitzWith.const (c a)).lipschitzOnWith).absolutelyContinuousOnInterval
    exact h2.add h1
  have hd {c g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) :
      ∀ᵐ x, x ∈ uIcc a b → deriv (C c g) x = g x := by
    filter_upwards [hg.ae_hasDerivAt_integral] with x hx hxI
    exact ((hx hxI a hau).const_add (c a)).deriv
  have key := (hac (c := c₁) hg₁).integral_deriv_mul_eq_sub (hac (c := c₂) hg₂)
  rw [hC h₁ b ⟨hab, le_rfl⟩, hC h₂ b ⟨hab, le_rfl⟩, hC h₁ a ha, hC h₂ a ha] at key
  rw [← key]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hd (c := c₁) hg₁, hd (c := c₂) hg₂] with x h3 h4 hx
  have hxu : x ∈ uIcc a b := uIoc_subset_uIcc hx
  have hxI : x ∈ Icc a b := by rwa [uIcc_of_le hab] at hxu
  rw [h3 hxu, h4 hxu, hC h₁ x hxI, hC h₂ x hxI]

-- A smooth bump function with bounded second derivative.
theorem exists_cutoff : ∃ κ κ' κ'' : ℝ → ℝ, (∀ s, HasDerivAt κ (κ' s) s) ∧
    (∀ s, HasDerivAt κ' (κ'' s) s) ∧ Continuous κ'' ∧ (∀ s, 0 ≤ κ s) ∧ (∀ s, κ s ≤ 1) ∧
    (∀ s, |s| ≤ 1 → κ s = 1) ∧ (∀ s, 2 < |s| → κ s = 0) ∧ ∃ B, 0 ≤ B ∧ ∀ s, |κ'' s| ≤ B := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  have hφ' : ContDiff ℝ ∞ (deriv φ) := by
    have h : ContDiff ℝ (∞ + 1) φ := by simpa using hφ
    exact h.deriv'
  have hφ'' : Continuous (deriv (deriv φ)) := by
    have h : ContDiff ℝ (∞ + 1) (deriv φ) := by simpa using hφ'
    exact h.deriv'.continuous
  have h1 (s : ℝ) : HasDerivAt φ (deriv φ s) s := (hφ.differentiable (by simp) s).hasDerivAt
  have h2 (s : ℝ) : HasDerivAt (deriv φ) (deriv (deriv φ) s) s :=
    (hφ'.differentiable (by simp) s).hasDerivAt
  have h0 : ∀ s, 2 < |s| → φ s = 0 := fun s hs ↦ by
    refine φ.zero_of_le_dist ?_
    simpa [Real.dist_eq] using hs.le
  refine ⟨φ, deriv φ, deriv (deriv φ), h1, h2, hφ'', fun s ↦ φ.nonneg, fun s ↦ φ.le_one,
    fun s hs ↦ ?_, h0, ?_⟩
  · refine φ.one_of_mem_closedBall ?_
    simpa [Real.dist_eq] using hs
  · exact IsSubharmonicStarMap.exists_forall_abs_le_of_forall_lt_abs hφ''
      (IsSubharmonicStarMap.deriv_eq_zero_of_forall_lt_abs h2
        (IsSubharmonicStarMap.deriv_eq_zero_of_forall_lt_abs h1 h0))

-- A smooth step function with bounded derivative.
theorem exists_smooth_step : ∃ σ σ' σ'' : ℝ → ℝ, (∀ s, HasDerivAt σ (σ' s) s) ∧
    (∀ s, HasDerivAt σ' (σ'' s) s) ∧ Continuous σ'' ∧ (∀ s, 0 ≤ σ s) ∧ (∀ s ≤ 0, σ s = 0) ∧
    (∀ s, 1 ≤ s → σ s = 1) ∧ (∀ s < 0, σ' s = 0) ∧ (∀ s, 1 < s → σ' s = 0) ∧
    ∃ T, 0 ≤ T ∧ ∀ s, |σ' s| ≤ T := by
  let φ := Real.smoothTransition
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff
  have hφ' : ContDiff ℝ ∞ (deriv φ) := by
    have h : ContDiff ℝ (∞ + 1) φ := by simpa using hφ
    exact h.deriv'
  have hφ'' : Continuous (deriv (deriv φ)) := by
    have h : ContDiff ℝ (∞ + 1) (deriv φ) := by simpa using hφ'
    exact h.deriv'.continuous
  have h1 (s : ℝ) : HasDerivAt φ (deriv φ s) s := (hφ.differentiable (by simp) s).hasDerivAt
  have h2 (s : ℝ) : HasDerivAt (deriv φ) (deriv (deriv φ) s) s :=
    (hφ'.differentiable (by simp) s).hasDerivAt
  have h3 : ∀ s < 0, deriv φ s = 0 := by
    intro s hs
    have h4 : φ =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
    exact (h1 s).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h4)
  have h4 : ∀ s, 1 < s → deriv φ s = 0 := by
    intro s hs
    have h4 : φ =ᶠ[𝓝 s] fun _ ↦ 1 := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact Real.smoothTransition.one_of_one_le (le_of_lt ht)
    exact (h1 s).unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq h4)
  refine ⟨φ, deriv φ, deriv (deriv φ), h1, h2, hφ'', Real.smoothTransition.nonneg,
    fun s ↦ Real.smoothTransition.zero_of_nonpos, fun s ↦ Real.smoothTransition.one_of_one_le,
    h3, h4, ?_⟩
  refine IsSubharmonicStarMap.exists_forall_abs_le_of_forall_lt_abs (a := 1) hφ'.continuous
    fun s hs ↦ ?_
  rcases lt_abs.1 hs with h | h
  · exact h4 s h
  · exact h3 s (by linarith)

-- An integral over `rect R` of a function bounded by `C` and supported in `a ≤ s ≤ b`.
theorem setIntegral_rect_le_of_support {R a b C : ℝ} {f : ℝ × ℝ → ℝ} (hab : a ≤ b)
    (ha : -R ≤ a) (hb : b ≤ R)
    (hf : ∀ p ∈ rect R, p.1 ∈ Icc a b → |f p| ≤ C) (hf0 : ∀ p, p.1 ∉ Icc a b → f p = 0) :
    ∫ p in rect R, f p ≤ C * ((b - a) * (2 * π)) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  set S : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 (2 * π) with hS
  have hSR : S ⊆ rect R := prod_mono_left (Icc_subset_Icc ha hb)
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have h1 : ∫ p in rect R, f p = ∫ p in S, f p := by
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_rect R) hSR
      fun p hp ↦ hf0 p fun h ↦ hp.2 ⟨h, hp.1.2⟩
  have h2 : volume S = ENNReal.ofReal ((b - a) * (2 * π)) := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_mul (sub_nonneg.2 hab)]
  have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S) (f := f) (C := C)
    (by rw [h2]; exact ENNReal.ofReal_lt_top) fun p hp ↦ hf p (hSR hp) hp.1
  rw [h1]
  refine (le_abs_self _).trans (h3.trans (le_of_eq ?_))
  rw [measureReal_def, h2, ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.2 hab) h2π)]

namespace IsSubharmonicStarMap

variable {B : Type*} {u : B → ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ}

-- Integration by parts in the first variable against the square of the height.
theorem setIntegral_deriv_mul_height_sq (h : IsSubharmonicStarMap u v) {R : ℝ} (hR : 0 < R)
    {gs gθ : ℝ × ℝ → ℝ} (hg : IsWeakGradient v R gs gθ) {χ χ' : ℝ → ℝ}
    (h1 : ∀ s, HasDerivAt χ (χ' s) s) (hc : Continuous χ') (ha : χ (-R) = 0) (hb : χ R = 0) :
    ∫ p in rect R, χ' p.1 * v p ^ 2 = -2 * ∫ p in rect R, χ p.1 * (v p * gs p) := by
  have hres := Measure.restrict_mono_set (volume : Measure (ℝ × ℝ)) (rect_subset_cylinder R)
  have cχ : Continuous χ := continuous_iff_continuousAt.2 fun s ↦ (h1 s).continuousAt
  have hS0 (p : ℝ × ℝ) (hp : p ∈ cylinder R) : |p.1| ≤ R := abs_le.2 hp.1
  have i1 := (h.integrable_mul_sq hc (a := fun p ↦ p) measurable_id hS0).mono_measure hres
  have hvL : MemLp v 2 (volume.restrict (rect R)) := by
    obtain ⟨M, hM⟩ := h.bounded R
    refine MemLp.of_bound h.measurable_height.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem (measurableSet_rect R)] with p hp
    exact hM p.1 p.2 (abs_le.2 hp.1)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn cχ.continuousOn
  have i2 : Integrable (fun p ↦ χ p.1 * (v p * gs p)) (volume.restrict (rect R)) := by
    refine (hvL.integrable_mul (hg.memLp_fst.mono_measure hres)).bdd_mul (c := C)
      (cχ.comp continuous_fst).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_rect R)] with p hp
    exact hC p.1 hp.1
  have i3 : Integrable (fun p ↦ χ' p.1 * v p ^ 2 + 2 * (χ p.1 * (v p * gs p)))
      (volume.restrict (rect R)) := i1.add (i2.const_mul 2)
  have key : ∫ p in rect R, (χ' p.1 * v p ^ 2 + 2 * (χ p.1 * (v p * gs p))) = 0 := by
    rw [volume_restrict_rect] at i3 ⊢
    rw [integral_prod_symm _ i3]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    have hres' : volume.restrict (Icc 0 (2 * π)) ≤ volume.restrict (Icc 0 (4 * π)) :=
      Measure.restrict_mono_set _ (Icc_subset_Icc_right (by linarith [pi_pos]))
    filter_upwards [ae_mono hres' hg.line_fst] with θ hθ
    obtain ⟨c, hcc, hvc, hgi, hcg⟩ := hθ
    have hRR : -R ≤ R := by linarith
    have huI : uIcc (-R) R = Icc (-R) R := uIcc_of_le hRR
    have hcc' : ContinuousOn c (uIcc (-R) R) := by rwa [huI]
    -- the square of `c`
    have hsq : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R,
        c y ^ 2 - c x ^ 2 = ∫ t in x..y, 2 * (c t * gs (t, θ)) := by
      have hle : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, x ≤ y →
          c y ^ 2 - c x ^ 2 = ∫ t in x..y, 2 * (c t * gs (t, θ)) := by
        intro x hx y hy hxy
        have hsub : Icc x y ⊆ Icc (-R) R := Icc_subset_Icc hx.1 hy.2
        have hgi' : IntervalIntegrable (fun t ↦ gs (t, θ)) volume x y :=
          hgi.mono_set (by rw [uIcc_of_le hxy, huI]; exact hsub)
        have h3 := mul_sub_mul_eq_integral_of_primitive hxy
          (fun a ha b hb ↦ hcg a (hsub ha) b (hsub hb)) hgi'
          (fun a ha b hb ↦ hcg a (hsub ha) b (hsub hb)) hgi'
        rw [sq, sq, h3]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        ring
      intro x hx y hy
      rcases le_total x y with hxy | hxy
      · exact hle x hx y hy hxy
      · rw [intervalIntegral.integral_symm, ← hle y hy x hx hxy]
        ring
    have hsqi : IntervalIntegrable (fun t ↦ 2 * (c t * gs (t, θ))) volume (-R) R :=
      (hgi.continuousOn_mul hcc').const_mul 2
    have h4 := mul_sub_mul_eq_integral_of_primitive hRR hsq hsqi
      (fun x _ y _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h1 t)
        (hc.intervalIntegrable _ _)).symm) (hc.intervalIntegrable _ _)
    rw [ha, hb, mul_zero, mul_zero, sub_zero] at h4
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hRR, h4]
    refine intervalIntegral.integral_congr_ae ?_
    have hvc' := (ae_restrict_iff' measurableSet_Icc).1 hvc
    filter_upwards [hvc'] with t ht htI
    have htI' : t ∈ Icc (-R) R := by
      rw [← huI]
      exact uIoc_subset_uIcc htI
    rw [ht htI']
    ring
  rw [integral_add i1 (i2.const_mul 2), integral_const_mul] at key
  linarith

-- The two energies against a test function supported in `|s| ≤ 2 * N` nearly agree, with an error
-- controlled by the energy near `s = -15 / 2 * N`.
theorem abs_setIntegral_sub_le_of_cutoff [Countable B] (h : IsSubharmonicStarMap u v) {N : ℝ}
    (hN : 1 ≤ N) {gs gθ : ℝ × ℝ → ℝ} (hg : IsWeakGradient v (10 * N) gs gθ) {χ χ' : ℝ → ℝ}
    (hχ1 : ∀ s, HasDerivAt χ (χ' s) s) (hχ'c : Continuous χ') (hχ0 : ∀ s, 0 ≤ χ s)
    (hχs : ∀ s, 2 * N < |s| → χ s = 0) {σ σ' σ'' κ : ℝ → ℝ} (hσ1 : ∀ s, HasDerivAt σ (σ' s) s)
    (hσ2 : ∀ s, HasDerivAt σ' (σ'' s) s) (hσc : Continuous σ'') (hσ0 : ∀ s, 0 ≤ σ s)
    (hσz : ∀ s ≤ 0, σ s = 0) (hσo : ∀ s, 1 ≤ s → σ s = 1) (hσ'z : ∀ s < 0, σ' s = 0)
    (hσ'o : ∀ s, 1 < s → σ' s = 0) {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ s, |σ' s| ≤ T)
    (hκc : Continuous κ) (hκ0 : ∀ s, 0 ≤ κ s) (hκ1 : ∀ s, |s| ≤ 1 → κ s = 1) :
    |(∫ p in rect (10 * N), χ p.1 * gs p ^ 2) - ∫ p in rect (10 * N), χ p.1 * gθ p ^ 2| ≤
      (∫ t in -(3 * N)..3 * N, χ t) / N * T *
        ∫ p in rect (10 * N), κ ((p.1 + 15 / 2 * N) / N) * (gs p ^ 2 + gθ p ^ 2) := by
  have hN0 : 0 < N := by linarith
  have hR : 0 < 10 * N := by linarith
  have hres := Measure.restrict_mono_set (volume : Measure (ℝ × ℝ))
    (rect_subset_cylinder (10 * N))
  have cχ : Continuous χ := continuous_iff_continuousAt.2 fun s ↦ (hχ1 s).continuousAt
  have cσ : Continuous σ := continuous_iff_continuousAt.2 fun s ↦ (hσ1 s).continuousAt
  have cσ' : Continuous σ' := continuous_iff_continuousAt.2 fun s ↦ (hσ2 s).continuousAt
  have hgs2 : Integrable (fun p ↦ gs p ^ 2) (volume.restrict (rect (10 * N))) :=
    hg.memLp_fst.integrable_sq.mono_measure hres
  have hgθ2 : Integrable (fun p ↦ gθ p ^ 2) (volume.restrict (rect (10 * N))) :=
    hg.memLp_snd.integrable_sq.mono_measure hres
  have hmulI {φ : ℝ → ℝ} (hφ : Continuous φ) {f : ℝ × ℝ → ℝ}
      (hf : Integrable f (volume.restrict (rect (10 * N)))) :
      Integrable (fun p ↦ φ p.1 * f p) (volume.restrict (rect (10 * N))) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(10 * N)) (b := 10 * N)).exists_bound_of_continuousOn
      hφ.continuousOn
    refine hf.bdd_mul (c := C) (hφ.comp continuous_fst).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_rect _)] with p hp
    exact hC p.1 hp.1
  set m := ∫ t in -(3 * N)..3 * N, χ t with hm
  have hm0 : 0 ≤ m := intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hχ0 t
  -- the primitive of `χ`, cut off to the left
  let P : ℝ → ℝ := fun s ↦ ∫ t in s..3 * N, χ t
  have hP1 (s : ℝ) : HasDerivAt P (-χ s) s :=
    intervalIntegral.integral_hasDerivAt_left (cχ.intervalIntegrable _ _)
      (cχ.stronglyMeasurableAtFilter _ _) cχ.continuousAt
  have cP : Continuous P := continuous_iff_continuousAt.2 fun s ↦ (hP1 s).continuousAt
  have hl (s : ℝ) : HasDerivAt (fun s ↦ (s + 8 * N) / N) (1 / N) s :=
    ((hasDerivAt_id s).add_const (8 * N)).div_const N
  let Θ : ℝ → ℝ := fun s ↦ P s * σ ((s + 8 * N) / N)
  let Θ' : ℝ → ℝ := fun s ↦ -χ s * σ ((s + 8 * N) / N) + P s * (σ' ((s + 8 * N) / N) * (1 / N))
  let Θ'' : ℝ → ℝ := fun s ↦ (-χ' s * σ ((s + 8 * N) / N) +
    -χ s * (σ' ((s + 8 * N) / N) * (1 / N))) + (-χ s * (σ' ((s + 8 * N) / N) * (1 / N)) +
      P s * (σ'' ((s + 8 * N) / N) * (1 / N) * (1 / N)))
  have hΘ1 (s : ℝ) : HasDerivAt Θ (Θ' s) s :=
    (hP1 s).mul ((hσ1 ((s + 8 * N) / N)).comp s (hl s))
  have hΘ2 (s : ℝ) : HasDerivAt Θ' (Θ'' s) s :=
    ((hχ1 s).neg.mul ((hσ1 ((s + 8 * N) / N)).comp s (hl s))).add
      ((hP1 s).mul (((hσ2 ((s + 8 * N) / N)).comp s (hl s)).mul_const (1 / N)))
  have hΘc : Continuous Θ'' := by fun_prop
  have hPz (s : ℝ) (hs : 2 * N < s) : P s = 0 := by
    have h1 : ∀ t ∈ uIcc s (3 * N), χ t = 0 := by
      intro t ht
      refine hχs t (lt_of_lt_of_le ?_ (le_abs_self t))
      have := ht.1
      rcases min_choice s (3 * N) with h2 | h2 <;> rw [h2] at this <;> linarith
    calc P s = ∫ _ in s..3 * N, (0 : ℝ) := intervalIntegral.integral_congr h1
      _ = 0 := intervalIntegral.integral_zero
  have hΘ0 (s : ℝ) : 0 ≤ Θ s := by
    refine mul_nonneg ?_ (hσ0 _)
    rcases le_or_gt s (3 * N) with h1 | h1
    · exact intervalIntegral.integral_nonneg h1 fun t _ ↦ hχ0 t
    · rw [hPz s (by linarith)]
  have hΘs (s : ℝ) (hs : 10 * N - 2 * N < |s|) : Θ s = 0 := by
    rcases lt_abs.1 hs with h1 | h1
    · simp only [Θ, hPz s (by linarith), zero_mul]
    · have h2 : (s + 8 * N) / N ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hN0.le
      simp only [Θ, hσz _ h2, mul_zero]
  have hΘ'eq (s : ℝ) : Θ' s = -χ s + m / N * σ' ((s + 8 * N) / N) := by
    have e1 : χ s * σ ((s + 8 * N) / N) = χ s := by
      by_cases h1 : 2 * N < |s|
      · rw [hχs s h1, zero_mul]
      · have h2 := (abs_le.1 (not_lt.1 h1)).1
        rw [hσo _ ((one_le_div hN0).2 (by linarith)), mul_one]
    have e2 : P s * σ' ((s + 8 * N) / N) = m * σ' ((s + 8 * N) / N) := by
      rcases le_or_gt s (-(3 * N)) with h1 | h1
      · have h2 : P s = m := by
          have h3 : ∫ t in s..-(3 * N), χ t = 0 := by
            have h4 : ∀ t ∈ uIcc s (-(3 * N)), χ t = 0 := by
              intro t ht
              rw [uIcc_of_le h1] at ht
              refine hχs t ?_
              rw [abs_of_nonpos (by linarith [ht.2])]
              linarith [ht.2]
            calc ∫ t in s..-(3 * N), χ t = ∫ _ in s..-(3 * N), (0 : ℝ) :=
                  intervalIntegral.integral_congr h4
              _ = 0 := intervalIntegral.integral_zero
          have h5 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (cχ.intervalIntegrable s (-(3 * N))) (cχ.intervalIntegrable (-(3 * N)) (3 * N))
          rw [h3, zero_add] at h5
          exact h5.symm
        rw [h2]
      · rw [hσ'o _ ((one_lt_div hN0).2 (by linarith)), mul_zero, mul_zero]
    simp only [Θ']
    rw [neg_mul, e1, ← mul_assoc, e2]
    ring
  have key := h.setIntegral_deriv_mul_sq_eq hR (H := 2 * N) (by linarith) hg hΘ1 hΘ2 hΘc hΘ0 hΘs
  -- expand both sides
  have cσN : Continuous fun s ↦ σ' ((s + 8 * N) / N) := by fun_prop
  have hexp {f : ℝ × ℝ → ℝ} (hf : Integrable f (volume.restrict (rect (10 * N)))) :
      ∫ p in rect (10 * N), Θ' p.1 * f p = -(∫ p in rect (10 * N), χ p.1 * f p) +
        m / N * ∫ p in rect (10 * N), σ' ((p.1 + 8 * N) / N) * f p := by
    have j1 := hmulI cχ hf
    have j2 := hmulI cσN hf
    have j3 := integral_add (j1.const_mul (-1)) (j2.const_mul (m / N))
    rw [integral_const_mul, integral_const_mul, neg_one_mul] at j3
    rw [← j3]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [hΘ'eq]
    ring
  rw [hexp hgs2, hexp hgθ2] at key
  have cκN : Continuous fun s ↦ κ ((s + 15 / 2 * N) / N) := by fun_prop
  have e1 : (∫ p in rect (10 * N), χ p.1 * gs p ^ 2) - ∫ p in rect (10 * N), χ p.1 * gθ p ^ 2 =
      m / N * ∫ p in rect (10 * N), σ' ((p.1 + 8 * N) / N) * (gs p ^ 2 - gθ p ^ 2) := by
    have j1 := integral_sub (hmulI cσN hgs2) (hmulI cσN hgθ2)
    have j2 : ∫ p in rect (10 * N), σ' ((p.1 + 8 * N) / N) * (gs p ^ 2 - gθ p ^ 2) =
        (∫ p in rect (10 * N), σ' ((p.1 + 8 * N) / N) * gs p ^ 2) -
          ∫ p in rect (10 * N), σ' ((p.1 + 8 * N) / N) * gθ p ^ 2 := by
      rw [← j1]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      simp only
      ring
    rw [j2]
    linarith
  rw [e1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ m / N), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun p ↦ abs_nonneg _)
    ((hmulI cκN (hgs2.add hgθ2)).const_mul T) (Eventually.of_forall fun p ↦ ?_))
  have h1 : |σ' ((p.1 + 8 * N) / N)| ≤ T * κ ((p.1 + 15 / 2 * N) / N) := by
    by_cases h2 : |(p.1 + 15 / 2 * N) / N| ≤ 1
    · rw [hκ1 _ h2, mul_one]
      exact hT _
    · have h3 : σ' ((p.1 + 8 * N) / N) = 0 := by
        rcases lt_abs.1 (not_le.1 h2) with h4 | h4
        · refine hσ'o _ ((one_lt_div hN0).2 ?_)
          have := (one_lt_div hN0).1 h4
          linarith
        · refine hσ'z _ (div_neg_of_neg_of_pos ?_ hN0)
          rw [← neg_div, one_lt_div hN0] at h4
          linarith
      rw [h3, abs_zero]
      exact mul_nonneg hT0 (hκ0 _)
  have h2 : |gs p ^ 2 - gθ p ^ 2| ≤ gs p ^ 2 + gθ p ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (gs p), sq_nonneg (gθ p)]
  simp only [abs_mul]
  calc _ ≤ T * κ ((p.1 + 15 / 2 * N) / N) * (gs p ^ 2 + gθ p ^ 2) :=
        mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hT0 (hκ0 _))
    _ = _ := by ring

-- **Main estimate.** For a subharmonic star map with height at most `C * exp (ρ * s)`, `ρ ≥ 0`, the
-- weighted integral of `(gs - ρ * v) ^ 2` over `|s| ≤ N` is at most a constant divided by `N`.
theorem exists_forall_exists_isWeakGradient_setIntegral_le [Countable B]
    (h : IsSubharmonicStarMap u v) {ρ C : ℝ} (hρ : 0 ≤ ρ)
    (hv : ∀ p, v p ≤ C * exp (ρ * p.1)) :
    ∃ C', ∀ N, 1 ≤ N → ∃ gs gθ, IsWeakGradient v (10 * N) gs gθ ∧
      ∃ χ : ℝ → ℝ, Continuous χ ∧ (∀ s, 0 ≤ χ s) ∧ (∀ s, |s| ≤ N → χ s = exp (-2 * ρ * s)) ∧
        ∫ p in rect (10 * N), χ p.1 * (gs p - ρ * v p) ^ 2 ≤ C' / N := by
  obtain ⟨κ, κ', κ'', hκ1, hκ2, hκc, hκ0, hκle, hκone, hκz, Bκ, hBκ0, hBκ⟩ := exists_cutoff
  obtain ⟨σ, σ', σ'', hσ1, hσ2, hσc, hσ0, hσz, hσo, hσ'z, hσ'o, T, hT0, hT⟩ := exists_smooth_step
  have cκ : Continuous κ := continuous_iff_continuousAt.2 fun s ↦ (hκ1 s).continuousAt
  have cκ' : Continuous κ' := continuous_iff_continuousAt.2 fun s ↦ (hκ2 s).continuousAt
  have hC0 : 0 ≤ C := by
    have h1 := (h.height_nonneg (0, 0)).trans (hv (0, 0))
    simpa using h1
  refine ⟨(2 * π + 12 * π * T) * Bκ * C ^ 2, fun N hN ↦ ?_⟩
  have hN0 : 0 < N := by linarith
  have hR : 0 < 10 * N := by linarith
  obtain ⟨gs, gθ, hg⟩ := h.exists_isWeakGradient hR
  have hres := Measure.restrict_mono_set (volume : Measure (ℝ × ℝ))
    (rect_subset_cylinder (10 * N))
  -- the test function
  let e : ℝ → ℝ := fun s ↦ exp (-2 * ρ * s)
  have he1 (s : ℝ) : HasDerivAt e (-2 * ρ * e s) s := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * ρ * s) (-2 * ρ) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 * ρ)
    have h2 := h1.exp
    simp only [e]
    convert h2 using 1
    ring
  have ce : Continuous e := continuous_iff_continuousAt.2 fun s ↦ (he1 s).continuousAt
  have he0 (s : ℝ) : 0 < e s := exp_pos _
  have hl (s : ℝ) : HasDerivAt (fun s ↦ s / N) (1 / N) s := (hasDerivAt_id s).div_const N
  let χ : ℝ → ℝ := fun s ↦ e s * κ (s / N)
  let χ' : ℝ → ℝ := fun s ↦ -2 * ρ * e s * κ (s / N) + e s * (κ' (s / N) * (1 / N))
  let χ'' : ℝ → ℝ := fun s ↦ (-2 * ρ * (-2 * ρ * e s) * κ (s / N) +
    -2 * ρ * e s * (κ' (s / N) * (1 / N))) + (-2 * ρ * e s * (κ' (s / N) * (1 / N)) +
      e s * (κ'' (s / N) * (1 / N) * (1 / N)))
  have hχ1 (s : ℝ) : HasDerivAt χ (χ' s) s := (he1 s).mul ((hκ1 (s / N)).comp s (hl s))
  have hχ2 (s : ℝ) : HasDerivAt χ' (χ'' s) s :=
    (((he1 s).const_mul (-2 * ρ)).mul ((hκ1 (s / N)).comp s (hl s))).add
      ((he1 s).mul (((hκ2 (s / N)).comp s (hl s)).mul_const (1 / N)))
  have hχc : Continuous χ'' := by fun_prop
  have hχ'c : Continuous χ' := by fun_prop
  have cχ : Continuous χ := by fun_prop
  have hχ0 (s : ℝ) : 0 ≤ χ s := mul_nonneg (he0 s).le (hκ0 _)
  have hχs (s : ℝ) (hs : 2 * N < |s|) : χ s = 0 := by
    have h1 : 2 < |s / N| := by
      rw [abs_div, abs_of_pos hN0, lt_div_iff₀ hN0]
      exact hs
    simp only [χ, hκz _ h1, mul_zero]
  have hχ's := deriv_eq_zero_of_forall_lt_abs hχ1 hχs
  have hend1 : 2 * N < |(-(10 * N))| := by
    rw [abs_neg]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have hend2 : 2 * N < |10 * N| := lt_of_lt_of_le (by linarith) (le_abs_self _)
  refine ⟨gs, gθ, hg, χ, cχ, hχ0, fun s hs ↦ ?_, ?_⟩
  · have h1 : |s / N| ≤ 1 := by
      rw [abs_div, abs_of_pos hN0]
      exact div_le_one_of_le₀ hs hN0.le
    simp only [χ, hκone _ h1, mul_one, e]
  -- integrability
  have hS0 (p : ℝ × ℝ) (hp : p ∈ cylinder (10 * N)) : |p.1| ≤ 10 * N := abs_le.2 hp.1
  have hgs2 : Integrable (fun p ↦ gs p ^ 2) (volume.restrict (rect (10 * N))) :=
    hg.memLp_fst.integrable_sq.mono_measure hres
  have hgθ2 : Integrable (fun p ↦ gθ p ^ 2) (volume.restrict (rect (10 * N))) :=
    hg.memLp_snd.integrable_sq.mono_measure hres
  have hv2 : Integrable (fun p ↦ v p ^ 2) (volume.restrict (rect (10 * N))) := by
    have := (h.integrable_mul_sq (χ := fun _ ↦ 1) continuous_const (a := fun p ↦ p)
      measurable_id hS0).mono_measure hres
    simpa only [one_mul] using this
  have hvL : MemLp v 2 (volume.restrict (rect (10 * N))) :=
    (memLp_two_iff_integrable_sq h.measurable_height.aestronglyMeasurable).2 hv2
  have hvgs : Integrable (fun p ↦ v p * gs p) (volume.restrict (rect (10 * N))) :=
    hvL.integrable_mul (hg.memLp_fst.mono_measure hres)
  have hmulI {φ : ℝ → ℝ} (hφ : Continuous φ) {f : ℝ × ℝ → ℝ}
      (hf : Integrable f (volume.restrict (rect (10 * N)))) :
      Integrable (fun p ↦ φ p.1 * f p) (volume.restrict (rect (10 * N))) := by
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := -(10 * N)) (b := 10 * N)).exists_bound_of_continuousOn
      hφ.continuousOn
    refine hf.bdd_mul (c := D) (hφ.comp continuous_fst).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_rect _)] with p hp
    exact hD p.1 hp.1
  have hvsq (p : ℝ × ℝ) : v p ^ 2 ≤ C ^ 2 * exp (2 * ρ * p.1) := by
    calc v p ^ 2 ≤ (C * exp (ρ * p.1)) ^ 2 := pow_le_pow_left₀ (h.height_nonneg p) (hv p) 2
      _ = C ^ 2 * exp (2 * ρ * p.1) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
  -- the energy inequality for `χ`, the integration by parts, and the comparison of the energies
  have hA := hg.energy h.height_nonneg χ χ' χ'' hχ0 hχ1 hχ2 hχc (hχs _ hend1) (hχs _ hend2)
    (hχ's _ hend1) (hχ's _ hend2)
  have hB := h.setIntegral_deriv_mul_height_sq hR hg hχ1 hχ'c (hχs _ hend1) (hχs _ hend2)
  have hD := h.abs_setIntegral_sub_le_of_cutoff hN hg hχ1 hχ'c hχ0 hχs hσ1 hσ2 hσc hσ0 hσz hσo
    hσ'z hσ'o hT0 hT cκ hκ0 hκone
  -- the energy near `s = -15 / 2 * N`
  have hE : ∫ p in rect (10 * N), κ ((p.1 + 15 / 2 * N) / N) * (gs p ^ 2 + gθ p ^ 2) ≤
      1 / 2 * (Bκ / N ^ 2 * (C ^ 2 * exp (-(11 * ρ * N))) * (4 * N * (2 * π))) := by
    have hl' (s : ℝ) : HasDerivAt (fun s ↦ (s + 15 / 2 * N) / N) (1 / N) s :=
      ((hasDerivAt_id s).add_const (15 / 2 * N)).div_const N
    have z1 (s : ℝ) (hs : s ∉ Icc (-(19 / 2) * N) (-(11 / 2) * N)) :
        2 < |(s + 15 / 2 * N) / N| := by
      rw [abs_div, abs_of_pos hN0, lt_div_iff₀ hN0]
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with h1 | h1
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    have w1 : -(10 * N) ∉ Icc (-(19 / 2) * N) (-(11 / 2) * N) := fun h1 ↦ by
      have := h1.1
      linarith
    have w2 : 10 * N ∉ Icc (-(19 / 2) * N) (-(11 / 2) * N) := fun h1 ↦ by
      have := h1.2
      linarith
    have hκ'z := deriv_eq_zero_of_forall_lt_abs hκ1 hκz
    have hκ''z := deriv_eq_zero_of_forall_lt_abs hκ2 hκ'z
    have h1 := hg.energy h.height_nonneg (fun s ↦ κ ((s + 15 / 2 * N) / N))
      (fun s ↦ κ' ((s + 15 / 2 * N) / N) * (1 / N))
      (fun s ↦ κ'' ((s + 15 / 2 * N) / N) * (1 / N) * (1 / N)) (fun s ↦ hκ0 _)
      (fun s ↦ (hκ1 _).comp s (hl' s)) (fun s ↦ ((hκ2 _).comp s (hl' s)).mul_const _)
      (by fun_prop) (hκz _ (z1 _ w1)) (hκz _ (z1 _ w2))
      (by simp only [hκ'z _ (z1 _ w1), zero_mul]) (by simp only [hκ'z _ (z1 _ w2), zero_mul])
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h2 := setIntegral_rect_le_of_support (R := 10 * N) (a := -(19 / 2) * N)
      (b := -(11 / 2) * N) (C := Bκ / N ^ 2 * (C ^ 2 * exp (-(11 * ρ * N))))
      (f := fun p ↦ κ'' ((p.1 + 15 / 2 * N) / N) * (1 / N) * (1 / N) * v p ^ 2) (by linarith)
      (by linarith) (by linarith) (fun p _ hp ↦ ?_) (fun p hp ↦ by
        simp only [hκ''z _ (z1 _ hp), zero_mul])
    · refine h2.trans (le_of_eq ?_)
      ring
    · rw [abs_mul, abs_of_nonneg (sq_nonneg (v p))]
      refine mul_le_mul ?_ ((hvsq p).trans ?_) (sq_nonneg _) (by positivity)
      · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)]
        calc _ ≤ Bκ * (1 / N) * (1 / N) := by gcongr; exact hBκ _
          _ = _ := by field_simp
      · refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (sq_nonneg _)
        nlinarith [hp.2]
  -- the total mass of `χ`
  have hm : ∫ t in -(3 * N)..3 * N, χ t ≤ 6 * N * exp (4 * ρ * N) := by
    have h1 : ∀ t ∈ Icc (-(3 * N)) (3 * N), χ t ≤ exp (4 * ρ * N) := by
      intro t _
      by_cases h2 : 2 * N < |t|
      · rw [hχs t h2]
        exact (exp_pos _).le
      · have h3 := (abs_le.1 (not_lt.1 h2)).1
        calc χ t ≤ e t * 1 := mul_le_mul_of_nonneg_left (hκle _) (he0 t).le
          _ ≤ exp (4 * ρ * N) := by
            rw [mul_one]
            refine exp_le_exp.2 ?_
            nlinarith
    calc _ ≤ ∫ _ in -(3 * N)..3 * N, exp (4 * ρ * N) :=
          intervalIntegral.integral_mono_on (by linarith) (cχ.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) h1
      _ = _ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have hm0 : 0 ≤ ∫ t in -(3 * N)..3 * N, χ t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hχ0 t
  set A := ∫ p in rect (10 * N), χ p.1 * gs p ^ 2 with hAdef
  set K := ∫ p in rect (10 * N), χ p.1 * gθ p ^ 2 with hKdef
  set Q := ∫ p in rect (10 * N), κ ((p.1 + 15 / 2 * N) / N) * (gs p ^ 2 + gθ p ^ 2) with hQ
  have hQ0 : 0 ≤ Q := integral_nonneg fun p ↦ mul_nonneg (hκ0 _) (by positivity)
  have herr : |A - K| ≤ 24 * π * T * Bκ * C ^ 2 / N := by
    calc |A - K| ≤ (∫ t in -(3 * N)..3 * N, χ t) / N * T * Q := hD
      _ ≤ (6 * N * exp (4 * ρ * N)) / N * T *
          (1 / 2 * (Bκ / N ^ 2 * (C ^ 2 * exp (-(11 * ρ * N))) * (4 * N * (2 * π)))) := by
        gcongr
      _ = 24 * π * T * Bκ * C ^ 2 / N * (exp (4 * ρ * N) * exp (-(11 * ρ * N))) := by
        field_simp
        ring
      _ ≤ 24 * π * T * Bκ * C ^ 2 / N * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.exp_add]
        refine Real.exp_le_one_iff.2 ?_
        nlinarith [mul_nonneg hρ hN0.le]
      _ = _ := mul_one _
  -- the integral of the second derivative of the cut-off function
  have hG : ∫ p in rect (10 * N), e p.1 * (κ'' (p.1 / N) * (1 / N) * (1 / N)) * v p ^ 2 ≤
      8 * π * Bκ * C ^ 2 / N := by
    have hκ''z := deriv_eq_zero_of_forall_lt_abs hκ2 (deriv_eq_zero_of_forall_lt_abs hκ1 hκz)
    have h2 := setIntegral_rect_le_of_support (R := 10 * N) (a := -(2 * N)) (b := 2 * N)
      (C := Bκ / N ^ 2 * C ^ 2)
      (f := fun p ↦ e p.1 * (κ'' (p.1 / N) * (1 / N) * (1 / N)) * v p ^ 2) (by linarith)
      (by linarith) (by linarith) (fun p _ _ ↦ ?_) (fun p hp ↦ ?_)
    · refine h2.trans (le_of_eq ?_)
      field_simp
      ring
    · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (v p)), abs_of_pos (he0 _), abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / N)]
      calc _ ≤ e p.1 * (Bκ * (1 / N) * (1 / N)) * (C ^ 2 * exp (2 * ρ * p.1)) := by
            have := he0 p.1
            gcongr
            · exact hBκ _
            · exact hvsq p
        _ = Bκ / N ^ 2 * C ^ 2 * (e p.1 * exp (2 * ρ * p.1)) := by
            field_simp
        _ = _ := by
            simp only [e]
            rw [← Real.exp_add, show -2 * ρ * p.1 + 2 * ρ * p.1 = 0 by ring, Real.exp_zero, mul_one]
    · have h3 : 2 < |p.1 / N| := by
        rw [abs_div, abs_of_pos hN0, lt_div_iff₀ hN0]
        by_contra! h4
        exact hp (abs_le.1 h4)
      simp only [hκ''z _ h3, zero_mul, mul_zero]
  have i0 := hmulI cχ hv2
  have i1 := hmulI hχ'c hv2
  have i2 := hmulI hχc hv2
  have i3 := hmulI cχ hgs2
  have i4 := hmulI cχ hgθ2
  have i5 := hmulI cχ hvgs
  set I₀ := ∫ p in rect (10 * N), χ p.1 * v p ^ 2 with hI₀
  set I₁ := ∫ p in rect (10 * N), χ' p.1 * v p ^ 2 with hI₁
  set I₂ := ∫ p in rect (10 * N), χ'' p.1 * v p ^ 2 with hI₂
  set X := ∫ p in rect (10 * N), χ p.1 * (v p * gs p) with hX
  have hG' : ∫ p in rect (10 * N), e p.1 * (κ'' (p.1 / N) * (1 / N) * (1 / N)) * v p ^ 2 =
      I₂ + 4 * ρ * I₁ + 4 * ρ ^ 2 * I₀ := by
    have j1 := integral_add (i2.add (i1.const_mul (4 * ρ))) (i0.const_mul (4 * ρ ^ 2))
    rw [integral_add' i2 (i1.const_mul (4 * ρ)), integral_const_mul, integral_const_mul] at j1
    rw [← j1]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [χ, χ', χ'', Pi.add_apply]
    ring
  have hAK : ∫ p in rect (10 * N), χ p.1 * (gs p ^ 2 + gθ p ^ 2) = A + K := by
    rw [hAdef, hKdef, ← integral_add i3 i4]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only
    ring
  have hA' : A + K ≤ 1 / 2 * I₂ := hAK ▸ hA
  have hfin : ∫ p in rect (10 * N), χ p.1 * (gs p - ρ * v p) ^ 2 =
      A - 2 * ρ * X + ρ ^ 2 * I₀ := by
    have j1 := integral_add (i3.sub (i5.const_mul (2 * ρ))) (i0.const_mul (ρ ^ 2))
    rw [integral_sub' i3 (i5.const_mul (2 * ρ)), integral_const_mul, integral_const_mul] at j1
    rw [← j1]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  have h1 := (abs_le.1 herr).2
  rw [hG'] at hG
  have e1 : (2 * π + 12 * π * T) * Bκ * C ^ 2 / N =
      1 / 4 * (8 * π * Bκ * C ^ 2 / N) + 1 / 2 * (24 * π * T * Bκ * C ^ 2 / N) := by ring
  rw [hfin, e1]
  have h2 : ρ * I₁ = -2 * ρ * X := by rw [hB]; ring
  nlinarith

end IsSubharmonicStarMap

end ValueDistribution
