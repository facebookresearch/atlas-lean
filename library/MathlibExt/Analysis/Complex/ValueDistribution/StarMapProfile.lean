/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.StarMapHomogeneous
public import MathlibExt.Analysis.Complex.ValueDistribution.StarProfile
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The profile of a homogeneous subharmonic star map

A subharmonic star map with countably many rays and height at most `C * exp (ρ * s)` on the whole
cylinder, with `ρ ≥ 0`, is almost everywhere the product of `exp (ρ * s)` and a continuous profile
on the circle. If the height is nonzero on a set of positive measure and no coordinate agrees with
the height almost everywhere, then `2 * ρ` is an integer `n ≥ 2`. For each coordinate there is a
fixed `k : ℕ` such that its integral over any finite cylinder is `k / n` times that of the height.
-/

public section

open Set MeasureTheory Real Filter Topology Function

namespace ValueDistribution

attribute [local instance] isFiniteMeasure_cylinder isFiniteMeasure_rect

-- Along a line on which `c` is a primitive of `g`, the oscillation of `exp (-ρ t) * c t` is
-- controlled by the weighted integral of `(g - ρ c) ^ 2`.
theorem sq_exp_mul_sub_le {S ρ : ℝ} (hS : 0 ≤ S) {c g : ℝ → ℝ} (hc : ContinuousOn c (Icc (-S) S))
    (hg : IntervalIntegrable g volume (-S) S)
    (hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume (-S) S)
    (hcg : ∀ x ∈ Icc (-S) S, ∀ y ∈ Icc (-S) S, c y - c x = ∫ t in x..y, g t) {x y : ℝ}
    (hx : x ∈ Icc (-S) S) (hy : y ∈ Icc (-S) S) :
    (exp (-ρ * y) * c y - exp (-ρ * x) * c x) ^ 2 ≤
      2 * S * ∫ t in -S..S, exp (-2 * ρ * t) * (g t - ρ * c t) ^ 2 := by
  wlog hxy : x ≤ y generalizing x y
  · have := this hy hx (le_of_not_ge hxy)
    rwa [← neg_sub, neg_sq] at this
  have hSS : -S ≤ S := by linarith
  have huI : uIcc (-S) S = Icc (-S) S := uIcc_of_le hSS
  have hcu : ContinuousOn c (uIcc (-S) S) := by rwa [huI]
  have hsub : Icc x y ⊆ Icc (-S) S := Icc_subset_Icc hx.1 hy.2
  have hsubu : uIcc x y ⊆ uIcc (-S) S := by rwa [uIcc_of_le hxy, huI]
  let e : ℝ → ℝ := fun t ↦ exp (-ρ * t)
  have he1 (t : ℝ) : HasDerivAt e (-ρ * e t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -ρ * s) (-ρ) t := by
      simpa using (hasDerivAt_id t).const_mul (-ρ)
    have h2 := h1.exp
    simp only [e]
    convert h2 using 1
    ring
  have ce : Continuous e := by fun_prop
  have cde : Continuous fun t ↦ -ρ * e t := by fun_prop
  have h1 := mul_sub_mul_eq_integral_of_primitive hxy (c₁ := e) (c₂ := c) (g₁ := fun t ↦ -ρ * e t)
    (g₂ := g) (fun a _ b _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ he1 t)
      (cde.intervalIntegrable _ _)).symm) (cde.intervalIntegrable _ _)
    (fun a ha b hb ↦ hcg a (hsub ha) b (hsub hb)) (hg.mono_set hsubu)
  -- the integrand and its square
  set q : ℝ → ℝ := fun t ↦ e t * (g t - ρ * c t) with hq
  have hq1 : IntervalIntegrable q volume (-S) S :=
    (hg.sub (hcu.intervalIntegrable.const_mul ρ)).continuousOn_mul ce.continuousOn
  have hq2 : IntervalIntegrable (fun t ↦ q t ^ 2) volume (-S) S := by
    have h2 : IntervalIntegrable (fun t ↦ g t ^ 2 - 2 * ρ * (g t * c t) + ρ ^ 2 * c t ^ 2)
        volume (-S) S :=
      (hg2.sub ((hg.mul_continuousOn hcu).const_mul (2 * ρ))).add
        ((hcu.pow 2).intervalIntegrable.const_mul (ρ ^ 2))
    refine (h2.continuousOn_mul (ce.pow 2).continuousOn).congr fun t _ ↦ ?_
    simp only [hq, Pi.pow_apply]
    ring
  have h2 : e y * c y - e x * c x = ∫ t in x..y, q t := by
    rw [h1]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hq]
    ring
  have h3 : (e y * c y - e x * c x) ^ 2 ≤ (y - x) * ∫ t in x..y, q t ^ 2 := by
    rw [h2]
    refine le_trans ?_ (sq_integral_abs_le hxy (hq1.mono_set hsubu) (hq2.mono_set hsubu))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (intervalIntegral.abs_integral_le_integral_abs hxy) 2
  have h4 : ∫ t in x..y, q t ^ 2 ≤ ∫ t in -S..S, q t ^ 2 :=
    intervalIntegral.integral_mono_interval hx.1 hxy hy.2
      (Eventually.of_forall fun t ↦ sq_nonneg _) hq2
  have h5 : 0 ≤ ∫ t in -S..S, q t ^ 2 :=
    intervalIntegral.integral_nonneg hSS fun t _ ↦ sq_nonneg _
  have h6 : ∫ t in -S..S, exp (-2 * ρ * t) * (g t - ρ * c t) ^ 2 = ∫ t in -S..S, q t ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hq, e]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [h6]
  refine h3.trans (mul_le_mul ?_ h4 ?_ (by linarith))
  · linarith [hx.1, hy.2]
  · exact intervalIntegral.integral_nonneg hxy fun t _ ↦ sq_nonneg _

-- Two `2π`-periodic functions that agree almost everywhere on a period agree almost everywhere.
theorem ae_eq_of_ae_eq_of_periodic {f g : ℝ → ℝ} (hf : Function.Periodic f (2 * π))
    (hg : Function.Periodic g (2 * π))
    (h : ∀ᵐ θ ∂volume.restrict (Icc 0 (2 * π)), f θ = g θ) : ∀ᵐ θ, f θ = g θ := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have h1 := (ae_restrict_iff' measurableSet_Icc).1 h
  have h2 : ∀ k : ℤ, ∀ᵐ θ : ℝ, θ - k * (2 * π) ∈ Icc 0 (2 * π) →
      f (θ - k * (2 * π)) = g (θ - k * (2 * π)) := fun k ↦
    (measurePreserving_sub_right volume ((k : ℝ) * (2 * π))).quasiMeasurePreserving.ae h1
  filter_upwards [ae_all_iff.2 h2] with θ hθ
  have h3 := Int.floor_le (θ / (2 * π))
  have h4 := Int.lt_floor_add_one (θ / (2 * π))
  rw [le_div_iff₀ h2π] at h3
  rw [div_lt_iff₀ h2π] at h4
  have h5 := hθ ⌊θ / (2 * π)⌋ ⟨by linarith, by linarith⟩
  rwa [hf.sub_int_mul_eq, hg.sub_int_mul_eq] at h5

-- A `2π`-periodic function that agrees almost everywhere on two periods with a function continuous
-- there agrees almost everywhere with a continuous `2π`-periodic function.
theorem exists_continuous_periodic_of_ae_eq {f c : ℝ → ℝ} (hf : Function.Periodic f (2 * π))
    (hc : ContinuousOn c (Icc 0 (4 * π)))
    (hfc : ∀ᵐ θ ∂volume.restrict (Icc 0 (4 * π)), f θ = c θ) :
    ∃ C : ℝ → ℝ, Continuous C ∧ Function.Periodic C (2 * π) ∧ ∀ᵐ θ, f θ = C θ := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hsub : Icc 0 (2 * π) ⊆ Icc 0 (4 * π) := Icc_subset_Icc_right (by linarith [pi_pos])
  have hfact : Fact ((0 : ℝ) < 2 * π) := ⟨h2π⟩
  have h1 := (ae_restrict_iff' measurableSet_Icc).1 hfc
  have h2 : ∀ᵐ θ : ℝ, θ + 2 * π ∈ Icc 0 (4 * π) → f (θ + 2 * π) = c (θ + 2 * π) :=
    (measurePreserving_add_right volume (2 * π)).quasiMeasurePreserving.ae h1
  have hper : ∀ θ ∈ Icc 0 (2 * π), c (θ + 2 * π) = c θ := by
    refine Measure.eqOn_Icc_of_ae_eq volume h2π.ne (f := fun θ ↦ c (θ + 2 * π)) (g := c) ?_ ?_
      (hc.mono hsub)
    · rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [h1, h2] with θ h3 h4 hθ
      rw [← h3 (hsub hθ), ← h4 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, hf]
    · exact hc.comp (by fun_prop) fun θ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h0 : c 0 = c (2 * π) := by
    have := hper 0 ⟨le_rfl, h2π.le⟩
    rw [zero_add] at this
    exact this.symm
  refine ⟨fun θ ↦ AddCircle.liftIco (2 * π) 0 c (θ : AddCircle (2 * π)),
    (AddCircle.liftIco_zero_continuous h0 (hc.mono hsub)).comp (AddCircle.continuous_mk' _),
    fun θ ↦ by simp only [AddCircle.coe_add_period], ?_⟩
  refine ae_eq_of_ae_eq_of_periodic hf (fun θ ↦ by simp only [AddCircle.coe_add_period]) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  have h3 : ∀ᵐ θ : ℝ, θ ≠ 2 * π := by simp [ae_iff, measure_singleton]
  filter_upwards [h1, h3] with θ h4 h5 hθ
  rw [h4 (hsub hθ), AddCircle.liftIco_zero_coe_apply ⟨hθ.1, lt_of_le_of_ne hθ.2 h5⟩]

-- A continuous map whose values are points of the star almost everywhere takes values in the star.
theorem isStarPoint_of_ae {B : Type*} {U : ℝ → ℝ} {W : B → ℝ → ℝ} (hU : Continuous U)
    (hW : ∀ b, Continuous (W b)) (h : ∀ᵐ θ, IsStarPoint (W · θ) (U θ)) (θ : ℝ) :
    IsStarPoint (W · θ) (U θ) := by
  have hU0 : ∀ θ, 0 ≤ U θ := by
    have h1 : (fun θ ↦ |U θ|) = U := (Continuous.ae_eq_iff_eq volume hU.abs hU).1
      (h.mono fun θ hθ ↦ abs_of_nonneg hθ.nonneg)
    intro θ
    rw [← h1]
    exact abs_nonneg _
  have hdich : ∀ b θ, W b θ = U θ ∨ W b θ = 0 := by
    intro b θ
    have h1 : (fun θ ↦ (W b θ - U θ) * W b θ) = fun _ ↦ 0 :=
      (Continuous.ae_eq_iff_eq volume (((hW b).sub hU).mul (hW b)) continuous_const).1
        (h.mono fun θ hθ ↦ by
          rcases hθ.eq_or_eq_zero b with h2 | h2 <;> simp [h2])
    rcases mul_eq_zero.1 (congrFun h1 θ) with h2 | h2
    · exact .inl (sub_eq_zero.1 h2)
    · exact .inr h2
  have hdisj : ∀ b c, b ≠ c → ∀ θ, W b θ * W c θ = 0 := by
    intro b c hbc θ
    have h1 : (fun θ ↦ W b θ * W c θ) = fun _ ↦ 0 :=
      (Continuous.ae_eq_iff_eq volume ((hW b).mul (hW c)) continuous_const).1
        (h.mono fun θ hθ ↦ by
          obtain ⟨-, ⟨-, h2⟩ | ⟨d, -, h2⟩⟩ := hθ
          · simp only at h2
            simp [h2 b]
          · rcases eq_or_ne b d with rfl | hbd
            · have := h2 c hbc.symm
              simp only at this
              simp [this]
            · have := h2 b hbd
              simp only at this
              simp [this])
    exact congrFun h1 θ
  refine ⟨hU0 θ, ?_⟩
  rcases (hU0 θ).eq_or_lt with h0 | h0
  · refine .inl ⟨h0.symm, fun b ↦ ?_⟩
    rcases hdich b θ with h1 | h1
    · simp only [h1, ← h0]
    · exact h1
  · right
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hU) θ h0
    have hball' : ∀ t ∈ Metric.ball θ δ, 0 < U t := fun t ht ↦ hball ht
    have hne : (ae (volume.restrict (Metric.ball θ δ))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero]
      exact (Metric.measure_ball_pos volume θ hδ).ne'
    obtain ⟨t, htb, ht⟩ := ((ae_restrict_mem Metric.isOpen_ball.measurableSet).and
      (ae_restrict_of_ae (s := Metric.ball θ δ) h)).exists
    obtain ⟨-, ⟨h1, -⟩ | ⟨b, hb, -⟩⟩ := ht
    · exact absurd h1 (hball' t htb).ne'
    · have hpre : IsPreconnected (Metric.ball θ δ) := (convex_ball θ δ).isPreconnected
      have hbθ : W b θ = U θ := by
        by_contra hne'
        have h1 : W b θ = 0 := (hdich b θ).resolve_left hne'
        obtain ⟨x, hx, hx1, hx2⟩ := isPreconnected_closed_iff.1 hpre {x | W b x = U x}
          {x | W b x = 0} (isClosed_eq (hW b) hU) (isClosed_eq (hW b) continuous_const)
          (fun x _ ↦ hdich b x) ⟨t, htb, hb⟩ ⟨θ, Metric.mem_ball_self hδ, h1⟩
        have h2 := hball' x hx
        simp only [mem_ofPred_eq] at hx1 hx2
        linarith
      refine ⟨b, hbθ, fun c hcb ↦ ?_⟩
      have h1 := hdisj b c hcb.symm θ
      rw [hbθ] at h1
      exact (mul_eq_zero.1 h1).resolve_left h0.ne'

-- A function with `g'' + ρ ^ 2 * g ≥ 0` is `ρ`-trigonometrically convex.
theorem two_mul_cos_mul_le_of_deriv_two {g g' g'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt g (g' x) x)
    (h2 : ∀ x, HasDerivAt g' (g'' x) x) (hc : Continuous g'') {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ x, 0 ≤ g'' x + ρ ^ 2 * g x) {θ t : ℝ} (ht : 0 ≤ t) (hρt : ρ * t ≤ π) :
    2 * cos (ρ * t) * g θ ≤ g (θ + t) + g (θ - t) := by
  have cg : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (h1 x).continuousAt
  let φ : ℝ → ℝ := fun x ↦ g (θ + x) + g (θ - x)
  let φ' : ℝ → ℝ := fun x ↦ g' (θ + x) - g' (θ - x)
  let φ'' : ℝ → ℝ := fun x ↦ g'' (θ + x) + g'' (θ - x)
  have d1 (x : ℝ) : HasDerivAt φ (φ' x) x := by
    have a1 := (h1 (θ + x)).comp_const_add θ x
    have a2 := (h1 (θ - x)).comp_const_sub θ x
    have a3 := a1.add a2
    rw [← sub_eq_add_neg] at a3
    exact a3
  have d2 (x : ℝ) : HasDerivAt φ' (φ'' x) x := by
    have a1 := (h2 (θ + x)).comp_const_add θ x
    have a2 := (h2 (θ - x)).comp_const_sub θ x
    have a3 := a1.sub a2
    rw [sub_neg_eq_add] at a3
    exact a3
  have hφ0 : φ' 0 = 0 := by simp [φ']
  have hφ00 : φ 0 = 2 * g θ := by simp only [φ, add_zero, sub_zero]; ring
  have cφ : Continuous φ := by fun_prop
  have cφ'' : Continuous φ'' := by fun_prop
  have hpos (x : ℝ) : 0 ≤ φ'' x + ρ ^ 2 * φ x := by
    have a1 := h (θ + x)
    have a2 := h (θ - x)
    simp only [φ, φ'']
    linarith
  change 2 * cos (ρ * t) * g θ ≤ φ t
  rcases hρ.eq_or_lt with h0 | h0
  · subst h0
    have e1 (x : ℝ) : HasDerivAt (fun x ↦ φ' x * (t - x) + φ x) (φ'' x * (t - x)) x := by
      have a1 : HasDerivAt (fun x ↦ φ' x * (t - x) + φ x) _ x :=
        ((d2 x).mul ((hasDerivAt_id' x).const_sub t)).add (d1 x)
      exact a1.congr_deriv (by ring)
    have e2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ e1 x)
      ((by fun_prop : Continuous fun x ↦ φ'' x * (t - x)).intervalIntegrable 0 t)
    have e3 : 0 ≤ ∫ x in 0..t, φ'' x * (t - x) := by
      refine intervalIntegral.integral_nonneg ht fun x hx ↦ mul_nonneg ?_ (by linarith [hx.2])
      simpa using hpos x
    rw [e2, hφ0, hφ00] at e3
    simp only [zero_mul, cos_zero, mul_one]
    linarith
  · have e1 (x : ℝ) : HasDerivAt (fun x ↦ φ' x * sin (ρ * (t - x)) + ρ * φ x * cos (ρ * (t - x)))
        ((φ'' x + ρ ^ 2 * φ x) * sin (ρ * (t - x))) x := by
      have a0 : HasDerivAt (fun x ↦ ρ * (t - x)) (-ρ) x := by
        have := ((hasDerivAt_id x).const_sub t).const_mul ρ
        simpa using this
      have a1 := ((d2 x).mul a0.sin).add (((d1 x).const_mul ρ).mul a0.cos)
      convert a1 using 1
      ring
    have e2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ e1 x)
      ((by fun_prop : Continuous fun x ↦
        (φ'' x + ρ ^ 2 * φ x) * sin (ρ * (t - x))).intervalIntegrable 0 t)
    have e3 : 0 ≤ ∫ x in 0..t, (φ'' x + ρ ^ 2 * φ x) * sin (ρ * (t - x)) := by
      refine intervalIntegral.integral_nonneg ht fun x hx ↦ mul_nonneg (hpos x) ?_
      refine sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hρ (by linarith [hx.2])) ?_
      nlinarith [hx.1]
    rw [e2, hφ0, hφ00] at e3
    simp only [sub_self, mul_zero, sin_zero, cos_zero, mul_one, zero_add, sub_zero, zero_mul] at e3
    have e4 : ρ * (2 * cos (ρ * t) * g θ) ≤ ρ * φ t := by linarith
    exact le_of_mul_le_mul_left e4 h0

namespace IsSubharmonicStarMap

variable {B : Type*} {u : B → ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ}

-- On almost every line, the normalised height is constant.
theorem ae_ae_ae_exp_mul_eq [Countable B] (h : IsSubharmonicStarMap u v) {ρ C : ℝ} (hρ : 0 ≤ ρ)
    (hv : ∀ p, v p ≤ C * exp (ρ * p.1)) {S : ℝ} (hS : 0 < S) :
    ∀ᵐ θ ∂volume.restrict (Icc 0 (2 * π)), ∀ᵐ x ∂volume.restrict (Icc (-S) S),
      ∀ᵐ y ∂volume.restrict (Icc (-S) S),
        exp (-ρ * y) * v (y, θ) = exp (-ρ * x) * v (x, θ) := by
  obtain ⟨C', hC'⟩ := h.exists_forall_exists_isWeakGradient_setIntegral_le hρ hv
  have hN (n : ℕ) : (1 : ℝ) ≤ n + 1 + S := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  choose gs gθ hg χ hχc hχ0 hχ1 hχI using fun n : ℕ ↦ hC' (n + 1 + S) (hN n)
  have hR (n : ℕ) : S ≤ 10 * (n + 1 + S) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  -- the weighted integrals along lines
  let q : ℕ → ℝ × ℝ → ℝ := fun n p ↦ exp (-2 * ρ * p.1) * (gs n p - ρ * v p) ^ 2
  have hqm (n : ℕ) : Measurable (q n) := by
    have a1 := (hg n).stronglyMeasurable_fst.measurable
    have a2 := h.measurable_height
    fun_prop
  have hq0 (n : ℕ) (p : ℝ × ℝ) : 0 ≤ q n p := by positivity
  let F : ℕ → ℝ → ENNReal := fun n θ ↦ ∫⁻ t in Icc (-S) S, ENNReal.ofReal (q n (t, θ))
  have hFm (n : ℕ) : Measurable (F n) :=
    Measurable.lintegral_prod_left' (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (q n p))
      (hqm n).ennreal_ofReal
  have hFI (n : ℕ) : ∫⁻ θ in Icc 0 (2 * π), F n θ ≤ ENNReal.ofReal (C' / (n + 1 + S)) := by
    have e1 : ∫⁻ θ in Icc 0 (2 * π), F n θ = ∫⁻ p in rect S, ENNReal.ofReal (q n p) := by
      rw [volume_restrict_rect, lintegral_prod_symm _ (hqm n).ennreal_ofReal.aemeasurable]
    have hsub : rect S ⊆ rect (10 * (n + 1 + S)) :=
      prod_mono_left (Icc_subset_Icc (by linarith [hR n]) (hR n))
    have hi : IntegrableOn (fun p ↦ χ n p.1 * (gs n p - ρ * v p) ^ 2)
        (rect (10 * (n + 1 + S))) := by
      have hres := Measure.restrict_mono_set (volume : Measure (ℝ × ℝ))
        (rect_subset_cylinder (10 * (n + 1 + S)))
      have hvL : MemLp v 2 (volume.restrict (rect (10 * (n + 1 + S)))) := by
        obtain ⟨M, hM⟩ := h.bounded (10 * (n + 1 + S))
        refine MemLp.of_bound h.measurable_height.aestronglyMeasurable M ?_
        filter_upwards [ae_restrict_mem (measurableSet_rect _)] with p hp
        exact hM p.1 p.2 (abs_le.2 hp.1)
      have hL : MemLp (fun p ↦ gs n p - ρ * v p) 2
          (volume.restrict (rect (10 * (n + 1 + S)))) :=
        ((hg n).memLp_fst.mono_measure hres).sub (hvL.const_mul ρ)
      obtain ⟨D, hD⟩ := (isCompact_Icc (a := -(10 * (n + 1 + S)))
        (b := 10 * (n + 1 + S))).exists_bound_of_continuousOn (hχc n).continuousOn
      refine hL.integrable_sq.bdd_mul (c := D)
        ((hχc n).comp continuous_fst).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_rect _)] with p hp
      exact hD p.1 hp.1
    have hqχ : ∀ p ∈ rect S, q n p = χ n p.1 * (gs n p - ρ * v p) ^ 2 := by
      intro p hp
      have h1 : |p.1| ≤ n + 1 + S := by
        have h2 : |p.1| ≤ S := abs_le.2 hp.1
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      simp only [q, hχ1 n p.1 h1]
    rw [e1, setLIntegral_congr_fun (measurableSet_rect S) (fun p hp ↦ by rw [hqχ p hp]),
      ← ofReal_integral_eq_lintegral_ofReal (hi.mono_set hsub)
        (Eventually.of_forall fun p ↦ mul_nonneg (hχ0 n _) (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hχI n))
    exact setIntegral_mono_set hi (Eventually.of_forall fun p ↦
      mul_nonneg (hχ0 n _) (sq_nonneg _)) (Eventually.of_forall hsub)
  have hinf : ∀ᵐ θ ∂volume.restrict (Icc 0 (2 * π)), ⨅ n, F n θ = 0 := by
    have h1 : ∫⁻ θ in Icc 0 (2 * π), ⨅ n, F n θ = 0 := by
      refine le_antisymm ?_ zero_le
      have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C' / (n + 1 + S))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        refine Tendsto.div_atTop tendsto_const_nhds ?_
        exact tendsto_atTop_add_const_right _ _
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      refine ge_of_tendsto' h2 fun n ↦ (le_trans ?_ (hFI n))
      exact lintegral_mono fun θ ↦ iInf_le _ n
    exact (lintegral_eq_zero_iff (Measurable.iInf hFm)).1 h1
  have hres' : volume.restrict (Icc 0 (2 * π)) ≤ volume.restrict (Icc 0 (4 * π)) :=
    Measure.restrict_mono_set _ (Icc_subset_Icc_right (by linarith [pi_pos]))
  have hsqi : ∀ᵐ θ ∂volume.restrict (Icc 0 (2 * π)), ∀ n : ℕ,
      IntervalIntegrable (fun t ↦ gs n (t, θ) ^ 2) volume (-S) S := by
    rw [ae_all_iff]
    intro n
    have h1 := (hg n).memLp_fst.integrable_sq
    rw [volume_restrict_cylinder] at h1
    filter_upwards [ae_mono hres' h1.prod_left_ae] with θ hθ
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    exact (show IntegrableOn (fun t ↦ gs n (t, θ) ^ 2) (Icc (-(10 * (n + 1 + S)))
      (10 * (n + 1 + S))) volume from hθ).mono_set (Icc_subset_Icc (by linarith [hR n]) (hR n))
  have hlines : ∀ᵐ θ ∂volume.restrict (Icc 0 (2 * π)), ∀ n : ℕ, ∃ c : ℝ → ℝ,
      ContinuousOn c (Icc (-S) S) ∧ (∀ᵐ s ∂volume.restrict (Icc (-S) S), v (s, θ) = c s) ∧
      IntervalIntegrable (fun t ↦ gs n (t, θ)) volume (-S) S ∧
      ∀ s ∈ Icc (-S) S, ∀ s' ∈ Icc (-S) S, c s' - c s = ∫ t in s..s', gs n (t, θ) := by
    rw [ae_all_iff]
    intro n
    filter_upwards [ae_mono hres' (hg n).line_fst] with θ hθ
    obtain ⟨c, h1, h2, h3, h4⟩ := hθ
    have hsub : Icc (-S) S ⊆ Icc (-(10 * (n + 1 + S))) (10 * (n + 1 + S)) :=
      Icc_subset_Icc (by linarith [hR n]) (hR n)
    refine ⟨c, h1.mono hsub, ae_mono (Measure.restrict_mono_set _ hsub) h2, ?_,
      fun s hs s' hs' ↦ h4 s (hsub hs) s' (hsub hs')⟩
    refine h3.mono_set ?_
    rwa [uIcc_of_le (by linarith), uIcc_of_le (by linarith [hR n])]
  filter_upwards [hinf, hsqi, hlines] with θ h1 h2 h3
  choose c hcc hvc hgi hcg using h3
  have hvc' : ∀ᵐ s ∂volume.restrict (Icc (-S) S), ∀ n, v (s, θ) = c n s := ae_all_iff.2 hvc
  have hmem : ∀ᵐ s ∂volume.restrict (Icc (-S) S), s ∈ Icc (-S) S :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [hvc', hmem] with x hx hxS
  filter_upwards [hvc', hmem] with y hy hyS
  have hSS : -S ≤ S := by linarith
  have key (n : ℕ) : ENNReal.ofReal ((exp (-ρ * y) * v (y, θ) - exp (-ρ * x) * v (x, θ)) ^ 2) ≤
      ENNReal.ofReal (2 * S) * F n θ := by
    have h4 := sq_exp_mul_sub_le (ρ := ρ) hS.le (hcc n) (hgi n) (h2 n) (hcg n) hxS hyS
    rw [← hx n, ← hy n] at h4
    refine (ENNReal.ofReal_le_ofReal h4).trans ?_
    rw [ENNReal.ofReal_mul (by linarith)]
    refine mul_le_mul_right (le_of_eq ?_) _
    have hcu : ContinuousOn (c n) (uIcc (-S) S) := by
      rw [uIcc_of_le hSS]
      exact hcc n
    have h5 : IntervalIntegrable
        (fun t ↦ exp (-2 * ρ * t) * (gs n (t, θ) - ρ * c n t) ^ 2) volume (-S) S := by
      have h6 : IntervalIntegrable (fun t ↦ gs n (t, θ) ^ 2 - 2 * ρ * (gs n (t, θ) * c n t) +
          ρ ^ 2 * c n t ^ 2) volume (-S) S :=
        ((h2 n).sub (((hgi n).mul_continuousOn hcu).const_mul (2 * ρ))).add
          ((hcu.pow 2).intervalIntegrable.const_mul (ρ ^ 2))
      refine (h6.continuousOn_mul
        (by fun_prop : Continuous fun t : ℝ ↦ exp (-2 * ρ * t)).continuousOn).congr fun t _ ↦ ?_
      ring
    rw [intervalIntegral.integral_of_le hSS, ← integral_Icc_eq_integral_Ioc]
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hSS] at h5
    rw [ofReal_integral_eq_lintegral_ofReal h5
      (Eventually.of_forall fun t ↦ mul_nonneg (exp_pos _).le (sq_nonneg _))]
    refine lintegral_congr_ae ?_
    filter_upwards [hvc n] with t ht
    simp only [q, ht]
  have h4 : ENNReal.ofReal ((exp (-ρ * y) * v (y, θ) - exp (-ρ * x) * v (x, θ)) ^ 2) ≤ 0 := by
    have h5 : ENNReal.ofReal (2 * S) * ⨅ n, F n θ = 0 := by rw [h1, mul_zero]
    rw [← h5, ENNReal.mul_iInf_of_ne (by simpa using hS) ENNReal.ofReal_ne_top]
    exact le_iInf key
  have h5 := ENNReal.ofReal_eq_zero.1 (le_antisymm h4 zero_le)
  have h6 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h5 (sq_nonneg _))
  linarith

-- On almost every line, the normalised functions `v - 2 * u b` are constant.
theorem ae_ae_ae_exp_mul_coord_eq [Countable B] (h : IsSubharmonicStarMap u v) {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hv : ∀ p, v p ≤ C * exp (ρ * p.1)) {S : ℝ} (hS : 0 < S) (b : B) :
    ∀ᵐ θ ∂volume.restrict (Icc 0 (2 * π)), ∀ᵐ x ∂volume.restrict (Icc (-S) S),
      ∀ᵐ y ∂volume.restrict (Icc (-S) S),
        exp (-ρ * y) * (v (y, θ) - 2 * u b (y, θ)) =
          exp (-ρ * x) * (v (x, θ) - 2 * u b (x, θ)) := by
  obtain ⟨gs, gθ, hg⟩ := h.exists_isWeakGradient_coord b hS
  have hres' : volume.restrict (Icc 0 (2 * π)) ≤ volume.restrict (Icc 0 (4 * π)) :=
    Measure.restrict_mono_set _ (Icc_subset_Icc_right (by linarith [pi_pos]))
  have hSS : -S < S := by linarith
  have hne : (ae (volume.restrict (Icc (-S) S))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Icc]
    simpa using hS
  filter_upwards [h.ae_ae_ae_exp_mul_eq hρ hv hS, ae_mono hres' hg.line_fst] with θ h1 h2
  obtain ⟨d, hd, hwd, -⟩ := h2
  obtain ⟨x₀, hx₀⟩ := h1.exists
  set U := exp (-ρ * x₀) * v (x₀, θ) with hU
  have hdsq : ∀ y ∈ Icc (-S) S, (exp (-ρ * y) * d y) ^ 2 = U ^ 2 := by
    refine Measure.eqOn_Icc_of_ae_eq volume hSS.ne (f := fun y ↦ (exp (-ρ * y) * d y) ^ 2)
      (g := fun _ ↦ U ^ 2) ?_ ?_ continuousOn_const
    · filter_upwards [hx₀, hwd] with y h3 h4
      rw [← h4, mul_pow, (h.isStarPoint (y, θ)).sub_two_mul_sq b, ← mul_pow, h3]
    · exact ((by fun_prop : Continuous fun y : ℝ ↦ exp (-ρ * y)).continuousOn.mul hd).pow 2
  have hconst : ∀ x ∈ Icc (-S) S, ∀ y ∈ Icc (-S) S, exp (-ρ * y) * d y = exp (-ρ * x) * d x := by
    rcases eq_or_ne U 0 with hU0 | hU0
    · have h3 : ∀ y ∈ Icc (-S) S, exp (-ρ * y) * d y = 0 := by
        intro y hy
        have := hdsq y hy
        rw [hU0] at this
        exact pow_eq_zero_iff two_ne_zero |>.1 (by simpa using this)
      intro x hx y hy
      rw [h3 x hx, h3 y hy]
    · have h3 := isPreconnected_Icc.eq_or_eq_neg_of_sq_eq (S := Icc (-S) S)
        (f := fun y ↦ exp (-ρ * y) * d y) (g := fun _ ↦ U)
        ((by fun_prop : Continuous fun y : ℝ ↦ exp (-ρ * y)).continuousOn.mul hd)
        continuousOn_const (fun y hy ↦ hdsq y hy) (fun _ ↦ hU0)
      intro x hx y hy
      rcases h3 with h3 | h3
      · exact (h3 hy).trans (h3 hx).symm
      · exact (h3 hy).trans (h3 hx).symm
  have hmem : ∀ᵐ s ∂volume.restrict (Icc (-S) S), s ∈ Icc (-S) S :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [hwd, hmem] with x hx hxS
  filter_upwards [hwd, hmem] with y hy hyS
  rw [hx, hy]
  exact hconst x hxS y hyS

-- For almost every abscissa `x`, the star map is almost everywhere determined by its values on the
-- circle at `x`.
theorem ae_ae_ae_eq_exp_mul [Countable B] (h : IsSubharmonicStarMap u v) {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hv : ∀ p, v p ≤ C * exp (ρ * p.1)) :
    ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, ∀ᵐ θ ∂volume.restrict (Icc 0 (2 * π)),
      exp (-ρ * y) * v (y, θ) = exp (-ρ * x) * v (x, θ) ∧
      ∀ b, exp (-ρ * y) * (v (y, θ) - 2 * u b (y, θ)) =
        exp (-ρ * x) * (v (x, θ) - 2 * u b (x, θ)) := by
  let P : ℝ → ℝ × ℝ → Prop := fun θ z ↦
    exp (-ρ * z.2) * v (z.2, θ) = exp (-ρ * z.1) * v (z.1, θ) ∧
      ∀ b, exp (-ρ * z.2) * (v (z.2, θ) - 2 * u b (z.2, θ)) =
        exp (-ρ * z.1) * (v (z.1, θ) - 2 * u b (z.1, θ))
  have hPm : MeasurableSet {q : ℝ × (ℝ × ℝ) | P q.1 q.2} := by
    have a1 := h.measurable_height
    have a2 := h.measurable_coord
    have e1 : {q : ℝ × (ℝ × ℝ) | P q.1 q.2} =
        {q | exp (-ρ * q.2.2) * v (q.2.2, q.1) = exp (-ρ * q.2.1) * v (q.2.1, q.1)} ∩
          ⋂ b, {q | exp (-ρ * q.2.2) * (v (q.2.2, q.1) - 2 * u b (q.2.2, q.1)) =
            exp (-ρ * q.2.1) * (v (q.2.1, q.1) - 2 * u b (q.2.1, q.1))} := by
      ext q
      simp [P]
    rw [e1]
    refine (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
      (MeasurableSet.iInter fun b ↦ ?_)
    have a3 := a2 b
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h1 : ∀ᵐ θ ∂volume.restrict (Icc 0 (2 * π)), ∀ᵐ z : ℝ × ℝ, P θ z := by
    have h2 := ae_all_iff.2 fun n : ℕ ↦
      (h.ae_ae_ae_exp_mul_eq hρ hv (S := n + 1) (by positivity)).and
        (ae_all_iff.2 fun b ↦ h.ae_ae_ae_exp_mul_coord_eq hρ hv (S := n + 1) (by positivity) b)
    filter_upwards [h2] with θ h3
    have hm : MeasurableSet {z : ℝ × ℝ | P θ (z.1, z.2)} := by
      have := hPm.preimage (f := fun z : ℝ × ℝ ↦ (θ, z)) (by fun_prop)
      simpa using this
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
    have h4 : ∀ n : ℕ, ∀ᵐ x : ℝ, x ∈ Icc (-((n : ℝ) + 1)) (n + 1) →
        ∀ᵐ y : ℝ, y ∈ Icc (-((n : ℝ) + 1)) (n + 1) → P θ (x, y) := by
      intro n
      obtain ⟨h5, h6⟩ := h3 n
      have h7 := (ae_restrict_iff' measurableSet_Icc).1 (h5.and (ae_all_iff.2 h6))
      filter_upwards [h7] with x hx hxI
      obtain ⟨h8, h9⟩ := hx hxI
      have h10 := (ae_restrict_iff' measurableSet_Icc).1 (h8.and (ae_all_iff.2 h9))
      exact h10
    filter_upwards [ae_all_iff.2 h4] with x hx
    have h5 : ∀ᵐ y : ℝ, ∀ n : ℕ, x ∈ Icc (-((n : ℝ) + 1)) (n + 1) →
        y ∈ Icc (-((n : ℝ) + 1)) (n + 1) → P θ (x, y) := by
      rw [ae_all_iff]
      intro n
      by_cases hxn : x ∈ Icc (-((n : ℝ) + 1)) (n + 1)
      · filter_upwards [hx n hxn] with y hy _
        exact hy
      · exact Eventually.of_forall fun y h6 ↦ absurd h6 hxn
    filter_upwards [h5] with y hy
    obtain ⟨n, hn⟩ := exists_nat_ge (max |x| |y|)
    refine hy n (abs_le.1 ?_) (abs_le.1 ?_)
    · linarith [(le_max_left |x| |y|).trans hn]
    · linarith [(le_max_right |x| |y|).trans hn]
  have h2 : ∀ᵐ z : ℝ × ℝ, ∀ᵐ θ ∂volume.restrict (Icc 0 (2 * π)), P θ z :=
    (Measure.ae_ae_comm hPm).1 h1
  rw [Measure.volume_eq_prod] at h2
  exact Measure.ae_ae_of_ae_prod h2

/-- **Homogeneous star maps.** A subharmonic star map with countably many rays and height at most
`C * exp (ρ * s)` everywhere, `ρ ≥ 0`, is almost everywhere the product of `exp (ρ * s)` and a
continuous `2π`-periodic map of the second variable to the star. -/
theorem exists_continuous_profile [Countable B] (h : IsSubharmonicStarMap u v) {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hv : ∀ p, v p ≤ C * exp (ρ * p.1)) :
    ∃ (U : ℝ → ℝ) (W : B → ℝ → ℝ), Continuous U ∧ (∀ b, Continuous (W b)) ∧
      Function.Periodic U (2 * π) ∧ (∀ b, Function.Periodic (W b) (2 * π)) ∧
      (∀ θ, IsStarPoint (W · θ) (U θ)) ∧
      ∀ᵐ p : ℝ × ℝ, v p = exp (ρ * p.1) * U p.2 ∧ ∀ b, u b p = exp (ρ * p.1) * W b p.2 := by
  -- a good circle
  obtain ⟨gs, gθ, hg⟩ := h.exists_isWeakGradient one_pos
  choose gs' gθ' hg' using fun b ↦ h.exists_isWeakGradient_coord b one_pos
  have hne : (ae (volume.restrict (Icc (-1 : ℝ) 1))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Icc]
    norm_num
  obtain ⟨x, hx1, hx2, hx3⟩ := ((ae_restrict_of_ae (s := Icc (-1 : ℝ) 1)
    (h.ae_ae_ae_eq_exp_mul hρ hv)).and (hg.line_snd.and
      (ae_all_iff.2 fun b ↦ (hg' b).line_snd))).exists
  obtain ⟨c, hc, hvc, -⟩ := hx2
  obtain ⟨V, hVc, hVp, hVe⟩ := exists_continuous_periodic_of_ae_eq
    (f := fun θ ↦ v (x, θ)) (fun θ ↦ h.periodic_height x θ) hc hvc
  have hD : ∀ b, ∃ D : ℝ → ℝ, Continuous D ∧ Function.Periodic D (2 * π) ∧
      ∀ᵐ θ, v (x, θ) - 2 * u b (x, θ) = D θ := by
    intro b
    obtain ⟨d, hd, hwd, -⟩ := hx3 b
    exact exists_continuous_periodic_of_ae_eq (f := fun θ ↦ v (x, θ) - 2 * u b (x, θ))
      (fun θ ↦ by simp only [h.periodic_height, h.periodic_coord]) hd hwd
  choose D hDc hDp hDe using hD
  set E := exp (-ρ * x) with hE
  have hE0 : 0 < E := exp_pos _
  let U : ℝ → ℝ := fun θ ↦ E * V θ
  let W : B → ℝ → ℝ := fun b θ ↦ E * ((V θ - D b θ) / 2)
  have hUc : Continuous U := by fun_prop
  have hWc (b : B) : Continuous (W b) := by
    have := hDc b
    fun_prop
  have hUp : Function.Periodic U (2 * π) := fun θ ↦ by simp only [U, hVp θ]
  have hWp (b : B) : Function.Periodic (W b) (2 * π) := fun θ ↦ by
    simp only [W, hVp θ, hDp b θ]
  have hWe (b : B) : ∀ᵐ θ, W b θ = E * u b (x, θ) := by
    filter_upwards [hVe, hDe b] with θ h1 h2
    simp only [W]
    rw [← h1, ← h2]
    ring
  have hstar : ∀ᵐ θ, IsStarPoint (W · θ) (U θ) := by
    filter_upwards [hVe, ae_all_iff.2 hWe] with θ h1 h2
    have h3 : (W · θ) = fun b ↦ E * u b (x, θ) := funext h2
    have h4 : U θ = E * v (x, θ) := by simp only [U, h1]
    rw [h3, h4]
    obtain ⟨h5, ⟨h6, h7⟩ | ⟨b, h6, h7⟩⟩ := h.isStarPoint (x, θ)
    · refine ⟨mul_nonneg hE0.le h5, .inl ⟨by rw [h6, mul_zero], fun b ↦ ?_⟩⟩
      simp only at h7
      simp only [h7 b, mul_zero]
    · refine ⟨mul_nonneg hE0.le h5, .inr ⟨b, ?_, fun c hc ↦ ?_⟩⟩
      · simp only at h6
        simp only [h6]
      · have := h7 c hc
        simp only at this
        simp only [this, mul_zero]
  refine ⟨U, W, hUc, hWc, hUp, hWp, isStarPoint_of_ae hUc hWc hstar, ?_⟩
  -- the product formula
  have hexp (y : ℝ) : exp (ρ * y) * exp (-ρ * y) = 1 := by
    rw [← Real.exp_add]
    simp
  have h1 : ∀ᵐ y : ℝ, ∀ᵐ θ : ℝ, v (y, θ) = exp (ρ * y) * U θ ∧
      ∀ b, u b (y, θ) = exp (ρ * y) * W b θ := by
    filter_upwards [hx1] with y hy
    have h2 : ∀ᵐ θ : ℝ, v (y, θ) = exp (ρ * y) * U θ := by
      refine ae_eq_of_ae_eq_of_periodic (fun θ ↦ h.periodic_height y θ)
        (fun θ ↦ by simp only [hUp θ]) ?_
      filter_upwards [hy, ae_restrict_of_ae hVe] with θ h3 h4
      calc v (y, θ) = exp (ρ * y) * exp (-ρ * y) * v (y, θ) := by rw [hexp, one_mul]
        _ = exp (ρ * y) * (exp (-ρ * y) * v (y, θ)) := by ring
        _ = exp (ρ * y) * U θ := by rw [h3.1, h4]
    have h3 : ∀ b, ∀ᵐ θ : ℝ, u b (y, θ) = exp (ρ * y) * W b θ := by
      intro b
      refine ae_eq_of_ae_eq_of_periodic (fun θ ↦ h.periodic_coord b y θ)
        (fun θ ↦ by simp only [hWp b θ]) ?_
      filter_upwards [hy, ae_restrict_of_ae (hWe b)] with θ h3 h4
      have h5 := h3.1
      have h6 := h3.2 b
      have h7 : exp (-ρ * y) * u b (y, θ) = E * u b (x, θ) := by linarith
      calc u b (y, θ) = exp (ρ * y) * exp (-ρ * y) * u b (y, θ) := by rw [hexp, one_mul]
        _ = exp (ρ * y) * (exp (-ρ * y) * u b (y, θ)) := by ring
        _ = exp (ρ * y) * W b θ := by rw [h7, h4]
    exact h2.and (ae_all_iff.2 h3)
  have hm : MeasurableSet {p : ℝ × ℝ | v (p.1, p.2) = exp (ρ * p.1) * U p.2 ∧
      ∀ b, u b (p.1, p.2) = exp (ρ * p.1) * W b p.2} := by
    have a1 := h.measurable_height
    have a2 := h.measurable_coord
    have a3 := hUc.measurable
    have a4 := fun b ↦ (hWc b).measurable
    have e1 : {p : ℝ × ℝ | v (p.1, p.2) = exp (ρ * p.1) * U p.2 ∧
        ∀ b, u b (p.1, p.2) = exp (ρ * p.1) * W b p.2} =
        {p | v (p.1, p.2) = exp (ρ * p.1) * U p.2} ∩
          ⋂ b, {p | u b (p.1, p.2) = exp (ρ * p.1) * W b p.2} := by
      ext q
      simp
    rw [e1]
    refine (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
      (MeasurableSet.iInter fun b ↦ ?_)
    have a5 := a2 b
    have a6 := a4 b
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  rw [Measure.volume_eq_prod]
  exact (Measure.ae_prod_iff_ae_ae hm).2 h1

-- A weakly subharmonic function that is almost everywhere the product of `exp (ρ * s)` and a
-- continuous profile has a `ρ`-trigonometrically convex profile.
theorem _root_.ValueDistribution.IsWeaklySubharmonic.trigConvex_of_ae_eq {w : ℝ × ℝ → ℝ}
    (hw : IsWeaklySubharmonic w) {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℝ → ℝ} (hf : Continuous f)
    (hwf : ∀ᵐ p : ℝ × ℝ, w p = exp (ρ * p.1) * f p.2) {θ t : ℝ} (ht : 0 ≤ t)
    (hρt : ρ * t ≤ π) : 2 * cos (ρ * t) * f θ ≤ f (θ + t) + f (θ - t) := by
  have hhaar := isAddHaarMeasure_volume_prod
  let E : ℝ × ℝ → ℝ := fun p ↦ exp (ρ * p.1) * f p.2
  have cE : Continuous E := by fun_prop
  have hloc : LocallyIntegrable w := by
    have h1 : LocallyIntegrable E := cE.locallyIntegrable
    exact h1.congr (hwf.mono fun p hp ↦ hp.symm)
  have hmoll (n : ℕ) (x : ℝ × ℝ) : moll n w x = moll n E x := by
    refine integral_congr_ae ?_
    have h1 := (quasiMeasurePreserving_sub_left (volume : Measure (ℝ × ℝ)) x).ae hwf
    filter_upwards [h1] with t ht
    simp only [ht, E]
  have hhom (n : ℕ) (s θ : ℝ) : moll n w (s, θ) = exp (ρ * s) * moll n w (0, θ) := by
    rw [hmoll, hmoll]
    simp only [moll, conv]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [E, Prod.fst_sub, Prod.snd_sub]
    rw [show ρ * (s - t.1) = ρ * s + ρ * (0 - t.1) by ring, Real.exp_add]
    ring
  have hlim (θ : ℝ) : Tendsto (fun n ↦ moll n w (0, θ)) atTop (𝓝 (f θ)) := by
    have h1 : Tendsto (fun n ↦ (bump n).rOut) atTop (𝓝 0) := by
      simp only [bump]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) h1 cE (0, θ)
    have h3 : E (0, θ) = f θ := by simp [E]
    rw [h3] at h2
    refine h2.congr fun n ↦ ?_
    rw [hmoll, moll, conv_eq_convolution]
  have hn (n : ℕ) : 2 * cos (ρ * t) * moll n w (0, θ) ≤
      moll n w (0, θ + t) + moll n w (0, θ - t) := by
    have hG := contDiff_moll hloc n
    have hΔ := laplacian_moll_nonneg hloc hw n
    refine two_mul_cos_mul_le_of_deriv_two (g := fun θ ↦ moll n w (0, θ))
      (g' := fun θ ↦ dy (moll n w) (0, θ)) (g'' := fun θ ↦ dy (dy (moll n w)) (0, θ))
      (fun θ ↦ hasDerivAt_dy hG 0 θ) (fun θ ↦ hasDerivAt_dy (contDiff_dy hG) 0 θ)
      ((contDiff_dy (contDiff_dy hG)).continuous.comp (by fun_prop)) hρ (fun θ ↦ ?_) ht hρt
    have hexp1 (s : ℝ) : HasDerivAt (fun s : ℝ ↦ exp (ρ * s)) (ρ * exp (ρ * s)) s := by
      have a1 : HasDerivAt (fun s : ℝ ↦ ρ * s) ρ s := by
        simpa using (hasDerivAt_id s).const_mul ρ
      convert a1.exp using 1
      ring
    have e1 (s : ℝ) : dx (moll n w) (s, θ) = ρ * exp (ρ * s) * moll n w (0, θ) := by
      have a1 := hasDerivAt_dx hG s θ
      have a2 := (hexp1 s).mul_const (moll n w (0, θ))
      refine a1.unique (a2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_))
      exact hhom n s θ
    have e2 : dx (dx (moll n w)) (0, θ) = ρ ^ 2 * moll n w (0, θ) := by
      have a1 := hasDerivAt_dx (contDiff_dx hG) 0 θ
      have a2 := ((hexp1 0).const_mul ρ).mul_const (moll n w (0, θ))
      have a3 := a1.unique (a2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ e1 s))
      rw [a3, mul_zero, Real.exp_zero]
      ring
    have h1 := hΔ (0, θ)
    rw [e2] at h1
    linarith
  exact le_of_tendsto_of_tendsto' ((hlim θ).const_mul _) ((hlim (θ + t)).add (hlim (θ - t))) hn

/-- **Classification of homogeneous star maps.** Let the height of a subharmonic star map with
countably many rays be at most `C * exp (ρ * s)` everywhere, `ρ ≥ 0`. If the height is not zero
almost everywhere and no coordinate agrees with the height almost everywhere, then `2 * ρ = n` for
an integer `n ≥ 2`, and the integrals over finite cylinders of every coordinate are a fixed multiple
`k / n`, `k : ℕ`, of those of the height. -/
theorem exists_nat_two_mul_eq [Countable B] (h : IsSubharmonicStarMap u v) {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hv : ∀ p, v p ≤ C * exp (ρ * p.1)) (hne : ¬ ∀ᵐ p, v p = 0)
    (hlab : ∀ b, ¬ ∀ᵐ p, u b p = v p) :
    ∃ n : ℕ, 2 ≤ n ∧ 2 * ρ = n ∧ ∀ b, ∃ k : ℕ, ∀ s₀ s₁ : ℝ,
      n * ∫ p in Icc s₀ s₁ ×ˢ Icc 0 (2 * π), u b p =
        k * ∫ p in Icc s₀ s₁ ×ˢ Icc 0 (2 * π), v p := by
  obtain ⟨U, W, hUc, hWc, hUp, hWp, hstar, hprod⟩ := h.exists_continuous_profile hρ hv
  have hconv : ∀ b θ t, 0 ≤ t → ρ * t ≤ π → 2 * cos (ρ * t) * (U θ - 2 * W b θ) ≤
      (U (θ + t) - 2 * W b (θ + t)) + (U (θ - t) - 2 * W b (θ - t)) := by
    intro b θ t ht hρt
    refine (h.subharmonic_coord b).trigConvex_of_ae_eq hρ (f := fun θ ↦ U θ - 2 * W b θ)
      (hUc.sub ((hWc b).const_mul 2)) ?_ ht hρt
    filter_upwards [hprod] with p hp
    rw [hp.1, hp.2 b]
    ring
  have hne' : ∃ θ, U θ ≠ 0 := by
    by_contra! h0
    refine hne ?_
    filter_upwards [hprod] with p hp
    rw [hp.1, h0, mul_zero]
  have hlab' : ∀ b, ∃ θ, W b θ ≠ U θ := by
    intro b
    by_contra! h0
    refine hlab b ?_
    filter_upwards [hprod] with p hp
    rw [hp.1, hp.2 b, h0]
  obtain ⟨n, hn, hnρ, hint⟩ := exists_nat_two_mul_eq_of_trigConvex hUc hWc hUp hWp hstar hconv hρ
    hne' hlab'
  refine ⟨n, hn, hnρ, fun b ↦ ?_⟩
  obtain ⟨k, hk⟩ := hint b
  refine ⟨k, fun s₀ s₁ ↦ ?_⟩
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hrect {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
      (hfg : ∀ᵐ p : ℝ × ℝ, f p = exp (ρ * p.1) * g p.2) :
      ∫ p in Icc s₀ s₁ ×ˢ Icc 0 (2 * π), f p =
        (∫ s in Icc s₀ s₁, exp (ρ * s)) * ∫ θ in 0..2 * π, g θ := by
    rw [integral_congr_ae (ae_restrict_of_ae hfg), Measure.volume_eq_prod,
      setIntegral_prod_mul (fun s ↦ exp (ρ * s)) g, intervalIntegral.integral_of_le h2π,
      integral_Icc_eq_integral_Ioc (x := 0)]
  rw [hrect (hprod.mono fun p hp ↦ hp.1), hrect (hprod.mono fun p hp ↦ hp.2 b)]
  linear_combination (∫ s in Icc s₀ s₁, exp (ρ * s)) * hk

end IsSubharmonicStarMap

end ValueDistribution
