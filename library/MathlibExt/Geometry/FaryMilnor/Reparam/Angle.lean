/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.ArgumentPrincipleSteps

/-!
# Angle reparametrization of a Morse unimodal periodic function

Let `f : ℝ → ℝ` be smooth and `2π`-periodic, with value `-1` at a nondegenerate minimum `t₁`,
value `1` at a nondegenerate maximum `t₂`, `f' > 0` on `(t₁, t₂)` and `f' < 0` on `(t₂, t₁ + 2π)`
(the predicate `FaryMilnor.Reparam.IsCosLike f t₁ t₂`). Then there is a smooth increasing lift `φ`
of a circle diffeomorphism with `f (φ x) = -cos x` for every `x`. Strict monotonicity of `f` on the
two intervals does not suffice: for `f t = -cos t ^ 3` no function `φ` with `f (φ x) = -cos x` for
every `x` is differentiable at `π / 2`.

The angle `θ` with `f = -cos ∘ θ` is the primitive of the angular speed
`√(f' ^ 2 / (1 - f ^ 2))`. Near the extrema the expression under the square root is smooth by the
Hadamard factorization `1 - f t ^ 2 = (t - a) ^ 2 g t` of a function with a double zero at `a`,
so the angular speed is smooth and positive everywhere. On `[t₁, t₂]` the angle agrees with
`arccos (-f)` and on `[t₂, t₁ + 2π]` with `2π - arccos (-f)`: these are continuous, take the same
value at the left end point, and have the same derivative in the interior of the interval. The map
`φ` is the inverse of `θ`.

## Main results

* `FaryMilnor.Reparam.contDiff_dslope`: the slope function of a smooth function is smooth.
* `FaryMilnor.Reparam.exists_eq_sq_mul`: the Hadamard factorization at a double zero.
* `FaryMilnor.Reparam.IsCosLike.exists_reparam`: the reparametrization `φ`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function
open scoped Real ContDiff

namespace MathlibExt.Geometry.FaryMilnor.Reparam

/-- **Smoothness of the slope function.** If `f : ℝ → ℝ` is smooth, then so is its slope function
`dslope f a`, equal to `(f t - f a) / (t - a)` for `t ≠ a` and to `f' a` at `a`. -/
private theorem contDiff_dslope {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (dslope f a) := by
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have key : dslope f a = fun t => ∫ s in Ioc (0 : ℝ) 1, deriv f (a + s * (t - a)) := by
    funext t
    rcases eq_or_ne t a with rfl | ht
    · simp [dslope_same]
    · rw [dslope_of_ne _ ht, slope_def_field, ← intervalIntegral.integral_of_le zero_le_one]
      have hc : t - a ≠ 0 := sub_ne_zero.2 ht
      have h1 : (∫ s in (0 : ℝ)..1, deriv f (a + s * (t - a))) =
          ∫ s in (0 : ℝ)..1, deriv f ((t - a) * s + a) := by
        congr 1; funext s; ring_nf
      rw [h1, intervalIntegral.integral_comp_mul_add (fun x => deriv f x) hc a]
      simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul]
      rw [intervalIntegral.integral_deriv_eq_sub
        (fun x _ => (hf.differentiable (by simp)).differentiableAt)
        (hd.continuous.intervalIntegrable _ _)]
      field_simp
  rw [key]
  have h : ContDiff ℝ ∞ (uncurry fun (t s : ℝ) => deriv f (a + s * (t - a))) :=
    hd.comp (contDiff_const.add (contDiff_snd.mul (contDiff_fst.sub contDiff_const)))
  exact h.parametric_integral (n := ⊤) isCompact_Icc Ioc_subset_Icc_self (by simp)

/-- **Hadamard factorization at a double zero.** A smooth function `k : ℝ → ℝ` with `k a = 0` and
`k' a = 0` factors as `k t = (t - a) ^ 2 * g t` with `g` smooth and `k'' a = 2 * g a`. -/
private theorem exists_eq_sq_mul {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) {a : ℝ} (h0 : k a = 0)
    (h1 : deriv k a = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, k t = (t - a) ^ 2 * g t) ∧
      deriv (deriv k) a = 2 * g a := by
  set g := dslope (dslope k a) a with hg_def
  have hg : ContDiff ℝ ∞ g := contDiff_dslope (contDiff_dslope hk a) a
  have hkg : ∀ t, k t = (t - a) ^ 2 * g t := by
    intro t
    have e1 := sub_smul_dslope k a t
    have e2 := sub_smul_dslope (dslope k a) a t
    rw [dslope_same, h1] at e2
    simp only [smul_eq_mul, h0, sub_zero] at e1 e2
    rw [← e1, ← e2]; ring
  refine ⟨g, hg, hkg, ?_⟩
  have hk_eq : k = fun t => (t - a) ^ 2 * g t := funext hkg
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hg'd : Differentiable ℝ (deriv g) :=
    ((contDiff_infty_iff_deriv.1 hg).2).differentiable (by simp)
  have hdk : deriv k = fun t => 2 * (t - a) * g t + (t - a) ^ 2 * deriv g t := by
    funext t
    have h : HasDerivAt (fun x => (x - a) ^ 2 * g x)
        (2 * (t - a) * g t + (t - a) ^ 2 * deriv g t) t := by
      have := (((hasDerivAt_id' t).sub_const a).pow 2).mul (hgd t).hasDerivAt
      convert this using 1; simp
    rw [hk_eq, h.deriv]
  have h : HasDerivAt (fun t => 2 * (t - a) * g t + (t - a) ^ 2 * deriv g t)
      (2 * (a - a) * deriv g a + 2 * g a + (2 * (a - a) * deriv g a +
        (a - a) ^ 2 * deriv (deriv g) a)) a := by
    have := ((((hasDerivAt_id' a).sub_const a).const_mul 2).mul (hgd a).hasDerivAt).add
      ((((hasDerivAt_id' a).sub_const a).pow 2).mul (hg'd a).hasDerivAt)
    convert this using 1; simp
  rw [hdk, h.deriv]; ring

private lemma eq_of_hasDerivAt_zero {D : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn D (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt D 0 x) : ∀ x ∈ Icc a b, D x = D a := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rfl
  obtain ⟨c, -, h⟩ := exists_hasDerivAt_eq_slope D (fun _ => 0) hax
    (hc.mono (Icc_subset_Icc le_rfl hx.2)) (fun y hy => hd y ⟨hy.1, hy.2.trans_le hx.2⟩)
  rw [eq_div_iff (sub_ne_zero.2 hax.ne')] at h
  linarith

/-- **Cosine-like periodic function.** A function $f \colon \mathbb{R} \to \mathbb{R}$ is
cosine-like with minimum time $t_1$ and maximum time $t_2$ when it is smooth and $2\pi$-periodic,
$t_1 < t_2 < t_1 + 2\pi$, $f(t_1) = -1$, $f(t_2) = 1$, $f' > 0$ on $(t_1, t_2)$, $f' < 0$ on
$(t_2, t_1 + 2\pi)$, $f''(t_1) > 0$ and $f''(t_2) < 0$. -/
structure IsCosLike (f : ℝ → ℝ) (t₁ t₂ : ℝ) : Prop where
  /-- **Smoothness.** The function is smooth. -/
  smooth : ContDiff ℝ ∞ f
  /-- **Periodicity.** The function is $2\pi$-periodic. -/
  periodic : Periodic f (2 * π)
  /-- **Order of the extrema.** The minimum time $t_1$ is less than the maximum time $t_2$. -/
  lt : t₁ < t₂
  /-- **Order within a period.** The maximum time is less than $t_1 + 2\pi$. -/
  lt_add : t₂ < t₁ + 2 * π
  /-- **Minimum value.** The value at the minimum time is $-1$. -/
  map_min : f t₁ = -1
  /-- **Maximum value.** The value at the maximum time is $1$. -/
  map_max : f t₂ = 1
  /-- **Increase.** The derivative is positive on $(t_1, t_2)$. -/
  deriv_pos : ∀ t ∈ Ioo t₁ t₂, 0 < deriv f t
  /-- **Decrease.** The derivative is negative on $(t_2, t_1 + 2\pi)$. -/
  deriv_neg : ∀ t ∈ Ioo t₂ (t₁ + 2 * π), deriv f t < 0
  /-- **Nondegenerate minimum.** The second derivative at $t_1$ is positive. -/
  deriv2_min : 0 < deriv (deriv f) t₁
  /-- **Nondegenerate maximum.** The second derivative at $t_2$ is negative. -/
  deriv2_max : deriv (deriv f) t₂ < 0

/-- **Square of the angular speed.** For $f \colon \mathbb{R} \to \mathbb{R}$ and
$t \in \mathbb{R}$, the number $f'(t)^2 / (1 - f(t)^2)$ when $f(t)^2 \ne 1$, and
$-f(t) f''(t)$ when $f(t)^2 = 1$. -/
def angleSpeedSq (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if f t ^ 2 = 1 then -(f t * deriv (deriv f) t) else deriv f t ^ 2 / (1 - f t ^ 2)

/-- **Angular speed.** For $f \colon \mathbb{R} \to \mathbb{R}$ and $t \in \mathbb{R}$, the square
root of the square of the angular speed: of $f'(t)^2 / (1 - f(t)^2)$ when $f(t)^2 \ne 1$, and of
$-f(t) f''(t)$ when $f(t)^2 = 1$. -/
def angleSpeed (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  √(angleSpeedSq f t)

/-- **Angle function.** For $f \colon \mathbb{R} \to \mathbb{R}$ and $t_1, t \in \mathbb{R}$, the
integral from $t_1$ to $t$ of the angular speed of $f$. -/
def angle (f : ℝ → ℝ) (t₁ t : ℝ) : ℝ :=
  ∫ x in t₁..t, angleSpeed f x

/-- Away from the points where `f t ^ 2 = 1`, where `f' t ≠ 0`, the square of the angular speed is
smooth and positive near `t`. -/
private theorem contDiffAt_angleSpeedSq_of_sq_lt_one {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {t : ℝ}
    (h1 : f t ^ 2 < 1) (h2 : deriv f t ≠ 0) :
    ContDiffAt ℝ ∞ (angleSpeedSq f) t ∧ 0 < angleSpeedSq f t := by
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hev : ∀ᶠ x in 𝓝 t, f x ^ 2 < 1 :=
    (hf.continuous.pow 2).continuousAt.eventually_lt continuousAt_const h1
  have heq : angleSpeedSq f =ᶠ[𝓝 t] fun x => deriv f x ^ 2 / (1 - f x ^ 2) :=
    hev.mono fun x hx => by simp [angleSpeedSq, hx.ne]
  refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ heq, ?_⟩
  · exact (hd.pow 2).contDiffAt.div (contDiff_const.sub (hf.pow 2)).contDiffAt (by linarith)
  · rw [heq.eq_of_nhds]
    exact div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h2))) (by linarith)

/-- At a point `a` with `f a ^ 2 = 1`, `f' a = 0` and `-(f a * f'' a) > 0`, isolated among the
points where `f ^ 2 = 1`, the square of the angular speed is smooth and positive near `a`. -/
private theorem contDiffAt_angleSpeedSq_of_sq_eq_one {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ}
    (h1 : f a ^ 2 = 1) (hd0 : deriv f a = 0) (h2 : 0 < -(f a * deriv (deriv f) a))
    (hne : ∀ᶠ x in 𝓝[≠] a, f x ^ 2 ≠ 1) :
    ContDiffAt ℝ ∞ (angleSpeedSq f) a ∧ 0 < angleSpeedSq f a := by
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hdd : Differentiable ℝ (deriv f) := hd.differentiable (by simp)
  set k : ℝ → ℝ := fun t => 1 - f t ^ 2 with hk_def
  have hk : ContDiff ℝ ∞ k := contDiff_const.sub (hf.pow 2)
  have hdk : deriv k = fun t => -(2 * f t * deriv f t) := funext fun t => by
    have h : HasDerivAt k (-(2 * f t * deriv f t)) t := by
      have := ((hfd t).hasDerivAt.pow 2).const_sub 1
      convert this using 1; simp
    exact h.deriv
  have hk0 : k a = 0 := by simp [k, h1]
  have hk1 : deriv k a = 0 := by rw [hdk]; simp [hd0]
  have hk2 : deriv (deriv k) a = -(2 * (f a * deriv (deriv f) a)) := by
    rw [hdk]
    have h : HasDerivAt (fun t => -(2 * f t * deriv f t))
        (-(2 * deriv f a * deriv f a + 2 * f a * deriv (deriv f) a)) a :=
      (((hfd a).hasDerivAt.const_mul 2).mul (hdd a).hasDerivAt).neg
    rw [h.deriv, hd0]; ring
  obtain ⟨g, hg, hkg, hg2⟩ := exists_eq_sq_mul hk hk0 hk1
  have hga : g a = -(f a * deriv (deriv f) a) := by linarith
  set p := dslope (deriv f) a with hp_def
  have hp : ContDiff ℝ ∞ p := contDiff_dslope hd a
  have hfp : ∀ t, deriv f t = (t - a) * p t := fun t => by
    have := sub_smul_dslope (deriv f) a t
    simp only [smul_eq_mul, hd0, sub_zero] at this
    exact this.symm
  have hpa : p a = deriv (deriv f) a := dslope_same _ _
  have hD : deriv (deriv f) a ≠ 0 := by
    rintro h; rw [h] at h2; simp at h2
  have heq : angleSpeedSq f =ᶠ[𝓝 a] fun t => p t ^ 2 / g t := by
    filter_upwards [eventually_nhdsWithin_iff.1 hne] with x hx
    rcases eq_or_ne x a with h | hxa
    · rw [h]
      simp only [angleSpeedSq, h1, ↓reduceIte]
      rw [hga, hpa, eq_div_iff h2.ne']
      linear_combination (deriv (deriv f) a) ^ 2 * h1
    · have hx' := hx hxa
      simp only [angleSpeedSq, hx', ↓reduceIte]
      have : 1 - f x ^ 2 = (x - a) ^ 2 * g x := hkg x
      rw [this, hfp x, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 (sub_ne_zero.2 hxa))]
  refine ⟨(((hp.pow 2).contDiffAt).div hg.contDiffAt
    (by rw [hga]; exact h2.ne')).congr_of_eventuallyEq heq, ?_⟩
  rw [heq.eq_of_nhds, hga, hpa]
  exact div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD))) h2

namespace IsCosLike

variable {f : ℝ → ℝ} {t₁ t₂ : ℝ}

private lemma continuous (hf : IsCosLike f t₁ t₂) : Continuous f := hf.smooth.continuous

private lemma differentiable (hf : IsCosLike f t₁ t₂) : Differentiable ℝ f :=
  hf.smooth.differentiable (by simp)

private lemma two_pi_pos : (0 : ℝ) < 2 * π := by positivity

private lemma exists_mem_Ico (t₁ t : ℝ) :
    ∃ t' ∈ Ico t₁ (t₁ + 2 * π), ∃ n : ℤ, t = t' + n * (2 * π) :=
  ⟨toIcoMod two_pi_pos t₁ t, toIcoMod_mem_Ico _ _ _, toIcoDiv two_pi_pos t₁ t, by
    rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]⟩

private lemma strictMonoOn (hf : IsCosLike f t₁ t₂) : StrictMonoOn f (Icc t₁ t₂) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuous.continuousOn
    (fun x hx => hf.deriv_pos x (by rwa [interior_Icc] at hx))

private lemma strictAntiOn (hf : IsCosLike f t₁ t₂) : StrictAntiOn f (Icc t₂ (t₁ + 2 * π)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) hf.continuous.continuousOn
    (fun x hx => hf.deriv_neg x (by rwa [interior_Icc] at hx))

private lemma map_min_add (hf : IsCosLike f t₁ t₂) : f (t₁ + 2 * π) = -1 := by
  rw [hf.periodic t₁, hf.map_min]

private lemma bounds_left (hf : IsCosLike f t₁ t₂) {t : ℝ} (ht : t ∈ Ioo t₁ t₂) :
    -1 < f t ∧ f t < 1 := by
  have h1 := hf.strictMonoOn ⟨le_rfl, hf.lt.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  have h2 := hf.strictMonoOn ⟨ht.1.le, ht.2.le⟩ ⟨hf.lt.le, le_rfl⟩ ht.2
  rw [hf.map_min] at h1; rw [hf.map_max] at h2
  exact ⟨h1, h2⟩

private lemma bounds_right (hf : IsCosLike f t₁ t₂) {t : ℝ} (ht : t ∈ Ioo t₂ (t₁ + 2 * π)) :
    -1 < f t ∧ f t < 1 := by
  have h1 := hf.strictAntiOn ⟨ht.1.le, ht.2.le⟩ ⟨hf.lt_add.le, le_rfl⟩ ht.2
  have h2 := hf.strictAntiOn ⟨le_rfl, hf.lt_add.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  rw [hf.map_min_add] at h1; rw [hf.map_max] at h2
  exact ⟨h1, h2⟩

private lemma bounds_Icc (hf : IsCosLike f t₁ t₂) {t : ℝ} (ht : t ∈ Icc t₁ (t₁ + 2 * π)) :
    -1 ≤ f t ∧ f t ≤ 1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | h1
  · rw [hf.map_min]; norm_num
  rcases lt_trichotomy t t₂ with h2 | rfl | h2
  · have := hf.bounds_left ⟨h1, h2⟩; exact ⟨this.1.le, this.2.le⟩
  · rw [hf.map_max]; norm_num
  rcases eq_or_lt_of_le ht.2 with rfl | h3
  · rw [hf.map_min_add]; norm_num
  · have := hf.bounds_right ⟨h2, h3⟩; exact ⟨this.1.le, this.2.le⟩

private lemma bounds (hf : IsCosLike f t₁ t₂) (t : ℝ) : -1 ≤ f t ∧ f t ≤ 1 := by
  obtain ⟨t', ht', n, rfl⟩ := exists_mem_Ico t₁ t
  rw [hf.periodic.int_mul n t']
  exact hf.bounds_Icc ⟨ht'.1, ht'.2.le⟩

private lemma deriv_min (hf : IsCosLike f t₁ t₂) : deriv f t₁ = 0 := by
  refine IsLocalMin.deriv_eq_zero (IsMinOn.isLocalMin (s := univ) (fun x _ => ?_) univ_mem)
  change f t₁ ≤ f x
  rw [hf.map_min]; exact (hf.bounds x).1

private lemma deriv_max (hf : IsCosLike f t₁ t₂) : deriv f t₂ = 0 := by
  refine IsLocalMax.deriv_eq_zero (IsMaxOn.isLocalMax (s := univ) (fun x _ => ?_) univ_mem)
  change f x ≤ f t₂
  rw [hf.map_max]; exact (hf.bounds x).2

private lemma sq_lt_one_left (hf : IsCosLike f t₁ t₂) {t : ℝ} (ht : t ∈ Ioo t₁ t₂) :
    f t ^ 2 < 1 := by
  have := hf.bounds_left ht; nlinarith

private lemma sq_lt_one_right (hf : IsCosLike f t₁ t₂) {t : ℝ} (ht : t ∈ Ioo t₂ (t₁ + 2 * π)) :
    f t ^ 2 < 1 := by
  have := hf.bounds_right ht; nlinarith

private lemma periodic_angleSpeedSq (hf : IsCosLike f t₁ t₂) : Periodic (angleSpeedSq f) (2 * π) :=
  fun x => by
    simp only [angleSpeedSq, hf.periodic x, hf.periodic.deriv x,
      hf.periodic.deriv.deriv x]

private lemma angleSpeedSq_spec_of_mem (hf : IsCosLike f t₁ t₂) {t : ℝ}
    (ht : t ∈ Ico t₁ (t₁ + 2 * π)) :
    ContDiffAt ℝ ∞ (angleSpeedSq f) t ∧ 0 < angleSpeedSq f t := by
  rcases eq_or_lt_of_le ht.1 with rfl | h1
  · refine contDiffAt_angleSpeedSq_of_sq_eq_one hf.smooth (by rw [hf.map_min]; norm_num)
      hf.deriv_min (by rw [hf.map_min]; linarith [hf.deriv2_min]) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (show t₂ - 2 * π < t₁ by linarith [hf.lt_add]) hf.lt]
      with x hx hxne
    rcases lt_or_gt_of_ne (show x ≠ t₁ from hxne) with hlt' | hgt
    · rw [← hf.periodic x]
      exact (hf.sq_lt_one_right ⟨by linarith [hx.1], by linarith⟩).ne
    · exact (hf.sq_lt_one_left ⟨hgt, hx.2⟩).ne
  rcases lt_trichotomy t t₂ with h2 | rfl | h2
  · exact contDiffAt_angleSpeedSq_of_sq_lt_one hf.smooth (hf.sq_lt_one_left ⟨h1, h2⟩)
      (hf.deriv_pos t ⟨h1, h2⟩).ne'
  · refine contDiffAt_angleSpeedSq_of_sq_eq_one hf.smooth (by rw [hf.map_max]; norm_num)
      hf.deriv_max (by rw [hf.map_max]; linarith [hf.deriv2_max]) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds h1 hf.lt_add] with x hx hxne
    rcases lt_or_gt_of_ne (show x ≠ t from hxne) with hlt | hgt
    · exact (hf.sq_lt_one_left ⟨hx.1, hlt⟩).ne
    · exact (hf.sq_lt_one_right ⟨hgt, hx.2⟩).ne
  · exact contDiffAt_angleSpeedSq_of_sq_lt_one hf.smooth (hf.sq_lt_one_right ⟨h2, ht.2⟩)
      (hf.deriv_neg t ⟨h2, ht.2⟩).ne

private lemma angleSpeedSq_spec (hf : IsCosLike f t₁ t₂) (t : ℝ) :
    ContDiffAt ℝ ∞ (angleSpeedSq f) t ∧ 0 < angleSpeedSq f t := by
  obtain ⟨t', ht', n, rfl⟩ := exists_mem_Ico t₁ t
  have hper := hf.periodic_angleSpeedSq.int_mul n
  have hfun : angleSpeedSq f = angleSpeedSq f ∘ fun x => x - n * (2 * π) :=
    funext fun x => (hper.sub_eq x).symm
  have h := hf.angleSpeedSq_spec_of_mem ht'
  refine ⟨?_, by rw [hper t']; exact h.2⟩
  rw [hfun]
  have e : t' + n * (2 * π) - n * (2 * π) = t' := by ring
  rw [← e] at h
  have hs : ContDiffAt ℝ ∞ (fun x : ℝ => x - n * (2 * π)) (t' + n * (2 * π)) :=
    (contDiff_id.sub contDiff_const).contDiffAt
  exact h.1.comp (t' + n * (2 * π)) hs

private lemma contDiff_angleSpeed (hf : IsCosLike f t₁ t₂) : ContDiff ℝ ∞ (angleSpeed f) :=
  contDiff_iff_contDiffAt.2 fun t => (hf.angleSpeedSq_spec t).1.sqrt (hf.angleSpeedSq_spec t).2.ne'

private lemma angleSpeed_pos (hf : IsCosLike f t₁ t₂) (t : ℝ) : 0 < angleSpeed f t :=
  Real.sqrt_pos.2 (hf.angleSpeedSq_spec t).2

private lemma periodic_angleSpeed (hf : IsCosLike f t₁ t₂) : Periodic (angleSpeed f) (2 * π) :=
  fun x => by simp only [angleSpeed, hf.periodic_angleSpeedSq x]

private lemma hasDerivAt_angle (hf : IsCosLike f t₁ t₂) (t : ℝ) :
    HasDerivAt (angle f t₁) (angleSpeed f t) t :=
  (hf.contDiff_angleSpeed.continuous.integral_hasStrictDerivAt t₁ t).hasDerivAt

private lemma deriv_angle (hf : IsCosLike f t₁ t₂) : deriv (angle f t₁) = angleSpeed f :=
  funext fun t => (hf.hasDerivAt_angle t).deriv

private lemma contDiff_angle (hf : IsCosLike f t₁ t₂) : ContDiff ℝ ∞ (angle f t₁) :=
  contDiff_infty_iff_deriv.2 ⟨fun t => (hf.hasDerivAt_angle t).differentiableAt,
    by rw [hf.deriv_angle]; exact hf.contDiff_angleSpeed⟩

private lemma angleSpeed_eq {t : ℝ} (h : f t ^ 2 < 1) :
    angleSpeed f t = |deriv f t| / √(1 - f t ^ 2) := by
  simp only [angleSpeed, angleSpeedSq, h.ne, ↓reduceIte]
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]

private lemma hasDerivAt_arccos_neg (hf : IsCosLike f t₁ t₂) {t : ℝ} (h : f t ^ 2 < 1) :
    HasDerivAt (fun x => Real.arccos (-f x)) (deriv f t / √(1 - f t ^ 2)) t := by
  have h₁ : -f t ≠ -1 := fun h' => by nlinarith
  have h₂ : -f t ≠ 1 := fun h' => by nlinarith
  have := (Real.hasDerivAt_arccos h₁ h₂).comp t (hf.differentiable t).hasDerivAt.neg
  exact this.congr_deriv (by rw [neg_sq]; ring)

private lemma angle_eq_left (hf : IsCosLike f t₁ t₂) :
    ∀ t ∈ Icc t₁ t₂, angle f t₁ t = Real.arccos (-f t) := by
  have hc : ContinuousOn (fun t => angle f t₁ t - Real.arccos (-f t)) (Icc t₁ t₂) :=
    (hf.contDiff_angle.continuous.sub
      (Real.continuous_arccos.comp hf.continuous.neg)).continuousOn
  have hd : ∀ x ∈ Ioo t₁ t₂, HasDerivAt (fun t => angle f t₁ t - Real.arccos (-f t)) 0 x := by
    intro x hx
    have hsq := hf.sq_lt_one_left hx
    have := (hf.hasDerivAt_angle x).sub (hf.hasDerivAt_arccos_neg hsq)
    convert this using 1
    rw [angleSpeed_eq hsq, abs_of_pos (hf.deriv_pos x hx), sub_self]
  intro t ht
  have := eq_of_hasDerivAt_zero hc hd t ht
  have h0 : angle f t₁ t₁ = 0 := intervalIntegral.integral_same
  simp only [h0, hf.map_min, neg_neg, Real.arccos_one, sub_zero] at this
  linarith

private lemma angle_max (hf : IsCosLike f t₁ t₂) : angle f t₁ t₂ = π := by
  rw [hf.angle_eq_left t₂ ⟨hf.lt.le, le_rfl⟩, hf.map_max, Real.arccos_neg_one]

private lemma angle_eq_right (hf : IsCosLike f t₁ t₂) :
    ∀ t ∈ Icc t₂ (t₁ + 2 * π), angle f t₁ t = 2 * π - Real.arccos (-f t) := by
  have hc : ContinuousOn (fun t => angle f t₁ t - (2 * π - Real.arccos (-f t)))
      (Icc t₂ (t₁ + 2 * π)) :=
    (hf.contDiff_angle.continuous.sub
      (continuous_const.sub (Real.continuous_arccos.comp hf.continuous.neg))).continuousOn
  have hd : ∀ x ∈ Ioo t₂ (t₁ + 2 * π),
      HasDerivAt (fun t => angle f t₁ t - (2 * π - Real.arccos (-f t))) 0 x := by
    intro x hx
    have hsq := hf.sq_lt_one_right hx
    have := (hf.hasDerivAt_angle x).sub ((hf.hasDerivAt_arccos_neg hsq).const_sub (2 * π))
    convert this using 1
    rw [angleSpeed_eq hsq, abs_of_neg (hf.deriv_neg x hx)]
    ring
  intro t ht
  have := eq_of_hasDerivAt_zero hc hd t ht
  simp only [hf.angle_max, hf.map_max, Real.arccos_neg_one] at this
  linarith

private lemma angle_min_add (hf : IsCosLike f t₁ t₂) : angle f t₁ (t₁ + 2 * π) = 2 * π := by
  rw [hf.angle_eq_right _ ⟨hf.lt_add.le, le_rfl⟩, hf.map_min_add, neg_neg, Real.arccos_one,
    sub_zero]

private lemma cos_angle_of_mem (hf : IsCosLike f t₁ t₂) {t : ℝ} (ht : t ∈ Icc t₁ (t₁ + 2 * π)) :
    Real.cos (angle f t₁ t) = -f t := by
  have hb := hf.bounds t
  rcases le_total t t₂ with h | h
  · rw [hf.angle_eq_left t ⟨ht.1, h⟩, Real.cos_arccos (by linarith) (by linarith)]
  · rw [hf.angle_eq_right t ⟨h, ht.2⟩, Real.cos_two_pi_sub,
      Real.cos_arccos (by linarith) (by linarith)]

private lemma angle_add_two_pi (hf : IsCosLike f t₁ t₂) (t : ℝ) :
    angle f t₁ (t + 2 * π) = angle f t₁ t + 2 * π := by
  have hc := hf.contDiff_angleSpeed.continuous
  unfold angle
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable t₁ t)
    (hc.intervalIntegrable t (t + 2 * π)), hf.periodic_angleSpeed.intervalIntegral_add_eq t t₁]
  congr 1
  exact hf.angle_min_add

private lemma periodic_angle_sub (hf : IsCosLike f t₁ t₂) :
    Periodic (fun t => angle f t₁ t - t) (2 * π) :=
  fun t => by simp only [hf.angle_add_two_pi]; ring

private lemma cos_angle (hf : IsCosLike f t₁ t₂) (t : ℝ) : Real.cos (angle f t₁ t) = -f t := by
  obtain ⟨t', ht', n, rfl⟩ := exists_mem_Ico t₁ t
  have h : angle f t₁ (t' + n * (2 * π)) - (t' + n * (2 * π)) = angle f t₁ t' - t' :=
    hf.periodic_angle_sub.int_mul n t'
  have e : angle f t₁ (t' + n * (2 * π)) = angle f t₁ t' + n * (2 * π) := by linarith
  rw [e, Real.cos_add_int_mul_two_pi, hf.periodic.int_mul n t']
  exact hf.cos_angle_of_mem ⟨ht'.1, ht'.2.le⟩

/-- **Angle reparametrization.** For a cosine-like $f$, there is a smooth
$\varphi \colon \mathbb{R} \to \mathbb{R}$ with $\varphi' > 0$,
$\varphi(x + 2\pi) = \varphi(x) + 2\pi$ and $f(\varphi(x)) = -\cos x$ for every $x$. -/
theorem exists_reparam (hf : IsCosLike f t₁ t₂) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 < deriv φ x) ∧
      (∀ x, φ (x + 2 * π) = φ x + 2 * π) ∧ ∀ x, f (φ x) = -Real.cos x := by
  have hmono : StrictMono (angle f t₁) :=
    strictMono_of_deriv_pos fun x => by rw [hf.deriv_angle]; exact hf.angleSpeed_pos x
  have hcont : Continuous (angle f t₁) := hf.contDiff_angle.continuous
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (hf.periodic_angle_sub.compact_of_continuous two_pi_pos.ne'
      (hcont.sub continuous_id)).isBounded
  have hb : ∀ x, |angle f t₁ x - x| ≤ C := fun x => hC _ ⟨x, rfl⟩
  have htop : Tendsto (angle f t₁) atTop atTop :=
    tendsto_atTop_mono
      (fun x => by have := hb x; rw [abs_le] at this; simp only [id]; linarith)
      (tendsto_atTop_add_const_right _ (-C) tendsto_id)
  have hbot : Tendsto (angle f t₁) atBot atBot :=
    tendsto_atBot_mono
      (fun x => by have := hb x; rw [abs_le] at this; simp only [id]; linarith)
      (tendsto_atBot_add_const_right _ C tendsto_id)
  have hsurj := hcont.surjective htop hbot
  let e : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective (angle f t₁) hmono hsurj).toHomeomorph
  have he : ∀ x, e x = angle f t₁ x := fun x => rfl
  have hsymm : ∀ x, angle f t₁ (e.symm x) = x := fun x => by
    rw [← he]; exact e.apply_symm_apply x
  have hφ : ContDiff ℝ ∞ (e.symm : ℝ → ℝ) :=
    e.contDiff_symm_deriv (f' := angleSpeed f) (fun x => (hf.angleSpeed_pos x).ne')
      (fun x => hf.hasDerivAt_angle x) hf.contDiff_angle
  refine ⟨e.symm, hφ, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have hd := (hf.hasDerivAt_angle (e.symm x)).comp x
      ((hφ.differentiable (by simp)) x).hasDerivAt
    have hid : (angle f t₁ ∘ e.symm) = id := funext hsymm
    rw [hid] at hd
    have h1 := hd.unique (hasDerivAt_id x)
    have hpos := hf.angleSpeed_pos (e.symm x)
    by_contra hneg
    push Not at hneg
    nlinarith
  · apply hmono.injective
    rw [hsymm, hf.angle_add_two_pi, hsymm]
  · have := hf.cos_angle (e.symm x)
    rw [hsymm] at this
    linarith

end IsCosLike

end MathlibExt.Geometry.FaryMilnor.Reparam
