/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Analysis.Complex.HolomorphicModulusSaddle

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.LocalNormalForm

/-!
# Descending sectors at a simple saddle of a holomorphic modulus

Let `ζ` be a simple saddle of `|F|`, where `F` is holomorphic near `ζ`, and write
`F''(ζ) / (2 F(ζ)) = q e^{iφ}` with `q > 0`. Near `ζ` the region `|F z| < |F ζ|` consists of two
curvilinear sectors with vertex `ζ`, each of opening angle `π / 2`, whose bisecting directions are
`π / 2 - φ / 2` and `3 π / 2 - φ / 2`.

A curvilinear sector is here the image of a straight sector with vertex `0` under a conformal chart
`h` of a disc about `0`, with `h 0 = ζ` and `h' 0 = 1`. The condition on the derivative makes `h`
keep directions at the vertex, so the opening angle and the bisecting direction are read off the
straight sector. The two theorems on rays check this against the set itself, whatever the chart:
from the vertex, a ray starts inside the set when its direction is less than half the opening angle
away from the bisecting direction, and outside it when its direction is farther away than that.

## Main definitions

* `MathlibExt.Analysis.Complex.openSector`: the straight open sector with vertex `0`.
* `MathlibExt.Analysis.Complex.IsCurvilinearSector`: a curvilinear sector in the plane.

## Main results

* `MathlibExt.Analysis.Complex.IsCurvilinearSector.eventually_ray_mem` and
  `MathlibExt.Analysis.Complex.IsCurvilinearSector.eventually_ray_notMem`: the rays from the vertex
  that start inside and outside a curvilinear sector.
* `MathlibExt.Analysis.Complex.exists_chart_eq_mul_exp_sq_of_simple_saddle`: near a simple saddle,
  `F` is `w ↦ F ζ * exp (q e^{iφ} w ^ 2)` in a conformal chart with derivative `1` at the saddle.
* `MathlibExt.Analysis.Complex.exists_two_descending_sectors_of_simple_saddle`: the two descending
  sectors.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  §VIII.1, Eq. (2), pp. 543–544, and Theorem VIII.1, p. 545 (not read; unverified).
-/

public section

open Complex Filter Function Metric Set Topology
open scoped Real

open WantedExt.Combinatorics.HolomorphicModulusSaddleWanted

namespace MathlibExt.Analysis.Complex

/-- **Open sector with vertex `0`.** For real `α`, `β` and `r`, the set of the complex numbers
`ρ e^{iθ}` with `0 < ρ < r` and `|θ - α| < β / 2`. For `0 < β ≤ 2 π` and `r > 0` it is the open
circular sector with vertex `0`, radius `r`, opening angle `β` and bisecting direction `α`, measured
from the positive real direction. The vertex is not in the set. -/
@[expose] def openSector (α β r : ℝ) : Set ℂ :=
  {w | ∃ ρ θ : ℝ, 0 < ρ ∧ ρ < r ∧ |θ - α| < β / 2 ∧ w = ρ * exp (θ * I)}

/-- **Curvilinear sector.** A set `S ⊆ ℂ` is a curvilinear sector with vertex `ζ`, bisecting tangent
direction `α` and opening angle `β` if, for some radius `r > 0`, it is the image of the straight
sector `openSector α β r` under a map `h` that is holomorphic and injective on the open disc of
radius `r` about `0`, with `h 0 = ζ` and `deriv h 0 = 1`. As `h` has derivative `1` at the vertex,
it keeps directions there, so the two edges of `S` leave `ζ` in the directions `α - β / 2` and
`α + β / 2`. The directions are measured from the positive real direction, and the notion is meant
for `0 < β < 2 π`. The vertex is not in `S`. This definition by a conformal chart is fixed here. -/
@[expose] def IsCurvilinearSector (S : Set ℂ) (ζ : ℂ) (α β : ℝ) : Prop :=
  ∃ (h : ℂ → ℂ) (r : ℝ), 0 < r ∧ DifferentiableOn ℂ h (ball 0 r) ∧ InjOn h (ball 0 r) ∧
    h 0 = ζ ∧ deriv h 0 = 1 ∧ S = h '' openSector α β r

/-- For real `α`, `β` and `r`, the sector `openSector α β r` lies in the open disc of radius `r`
about `0`. -/
private lemma openSector_subset_ball (α β r : ℝ) : openSector α β r ⊆ ball 0 r := by
  rintro _ ⟨ρ, θ, hρ, hρr, -, rfl⟩
  simpa [norm_exp_ofReal_mul_I, abs_of_pos hρ] using hρr

/-- For real `α` and `β`, the directions `θ` with `|θ - α| < β / 2` fill an open cone with vertex
`0`: it is the image of an open strip under the exponential. -/
private lemma isOpen_cone (α β : ℝ) :
    IsOpen {w : ℂ | ∃ ρ θ : ℝ, 0 < ρ ∧ |θ - α| < β / 2 ∧ w = ρ * exp (θ * I)} := by
  have himage : {w : ℂ | ∃ ρ θ : ℝ, 0 < ρ ∧ |θ - α| < β / 2 ∧ w = ρ * exp (θ * I)} =
      exp '' {z : ℂ | |z.im - α| < β / 2} := by
    ext w
    constructor
    · rintro ⟨ρ, θ, hρ, hθ, rfl⟩
      refine ⟨(Real.log ρ : ℝ) + θ * I, by simpa using hθ, ?_⟩
      rw [exp_add, ← ofReal_exp, Real.exp_log hρ]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨Real.exp z.re, z.im, Real.exp_pos _, hz, ?_⟩
      rw [ofReal_exp, ← exp_add, re_add_im]
  rw [himage]
  exact isOpenMap_exp _ (isOpen_lt (by fun_prop) continuous_const)

/-- Let `h` be holomorphic and injective on the open disc of radius `r > 0` about `0`, with
`deriv h 0 = 1`, and let `C` be an open set that is mapped into itself by multiplication by any
positive real number. If `v ∈ C`, then for all small `t > 0` the point `h 0 + t v` is `h w` for some
`w ∈ C` with `‖w‖ < r`. -/
private lemma eventually_exists_mem_cone {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ h (ball 0 r)) (hinj : InjOn h (ball 0 r)) (h1 : deriv h 0 = 1)
    {C : Set ℂ} (hC : IsOpen C) (hmul : ∀ t : ℝ, 0 < t → ∀ w ∈ C, (t : ℂ) * w ∈ C) {v : ℂ}
    (hv : v ∈ C) : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ w ∈ C, w ∈ ball (0 : ℂ) r ∧ h w = h 0 + t * v := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  set g := invFunOn h (ball 0 r)
  have hg0 : g (h 0) = 0 := hinj.leftInvOn_invFunOn h0
  -- the inverse `g` has derivative `1` at the vertex, so `g (h 0 + t v) / t` tends to `v`
  have hg : HasDerivAt g 1 (h 0) := by
    simpa [h1] using Complex.hasDerivAt_invFunOn isOpen_ball hd hinj h0
  have hline : HasDerivAt (fun t : ℝ ↦ g (h 0 + t * v)) v 0 := by
    have hin : HasDerivAt (fun t : ℝ ↦ h 0 + (t : ℂ) * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add (h 0)
    have hg' : HasDerivAt g 1 (h 0 + ((0 : ℝ) : ℂ) * v) := by simpa using hg
    simpa [Function.comp_def] using hg'.comp (0 : ℝ) hin
  have hslope : ∀ᶠ t : ℝ in 𝓝[>] 0, (t : ℂ)⁻¹ * g (h 0 + t * v) ∈ C := by
    have := (hasDerivAt_iff_tendsto_slope_zero.mp hline).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi 0) ↦ (mem_Ioi.mp ht).ne')
    simpa [hg0] using this.eventually (hC.mem_nhds hv)
  have himage : ∀ᶠ t : ℝ in 𝓝[>] 0, h 0 + t * v ∈ h '' ball 0 r := by
    have hcont : Tendsto (fun t : ℝ ↦ h 0 + (t : ℂ) * v) (𝓝[>] 0) (𝓝 (h 0)) := by
      have : Continuous fun t : ℝ ↦ h 0 + (t : ℂ) * v := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hcont ((Complex.isOpen_image_of_injOn isOpen_ball hd hinj).mem_nhds
      (mem_image_of_mem h h0))
  filter_upwards [hslope, himage, self_mem_nhdsWithin] with t ht hit htpos
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt htpos)
  refine ⟨g (h 0 + t * v), ?_, invFunOn_mem hit, invFunOn_eq hit⟩
  simpa [mul_inv_cancel_left₀ ht0] using hmul t htpos _ ht

/-- For real `α` and `β`, the cone of the directions `θ` with `|θ - α| < β / 2` is mapped into
itself by multiplication by any positive real number `t`. -/
private lemma mul_mem_cone (α β : ℝ) (t : ℝ) (ht : 0 < t) (w : ℂ)
    (hw : w ∈ {w : ℂ | ∃ ρ θ : ℝ, 0 < ρ ∧ |θ - α| < β / 2 ∧ w = ρ * exp (θ * I)}) :
    (t : ℂ) * w ∈ {w : ℂ | ∃ ρ θ : ℝ, 0 < ρ ∧ |θ - α| < β / 2 ∧ w = ρ * exp (θ * I)} := by
  obtain ⟨ρ, θ, hρ, hθ, rfl⟩ := hw
  exact ⟨t * ρ, θ, mul_pos ht hρ, hθ, by push_cast; ring⟩

/-- **Rays that start inside a curvilinear sector.** Let `S` be a curvilinear sector with vertex
`ζ`, bisecting direction `α` and opening angle `β`, and let `θ` be a real number with
`|θ - α| < β / 2`. Then `ζ + t e^{iθ}` lies in `S` for all sufficiently small `t > 0`.

Source: derived here. -/
theorem IsCurvilinearSector.eventually_ray_mem {S : Set ℂ} {ζ : ℂ} {α β θ : ℝ}
    (hS : IsCurvilinearSector S ζ α β) (hθ : |θ - α| < β / 2) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ζ + t * exp (θ * I) ∈ S := by
  obtain ⟨h, r, hr, hd, hinj, rfl, h1, rfl⟩ := hS
  filter_upwards [eventually_exists_mem_cone hr hd hinj h1 (isOpen_cone α β) (mul_mem_cone α β)
    ⟨1, θ, one_pos, hθ, by rw [ofReal_one, one_mul]⟩] with t ⟨w, ⟨ρ, θ', hρ, hθ', hw⟩, hwr, hwt⟩
  refine ⟨w, ⟨ρ, θ', hρ, ?_, hθ', hw⟩, hwt⟩
  simpa [hw, norm_exp_ofReal_mul_I, abs_of_pos hρ] using hwr

/-- **Rays that start outside a curvilinear sector.** Let `S` be a curvilinear sector with vertex
`ζ`, bisecting direction `α` and opening angle `β`, and let `θ` be a real number such that
`|θ - α - 2 π k| > β / 2` for every integer `k`, so that no angle of the closed range of the sector
gives the same direction as `θ`. Then `ζ + t e^{iθ}` lies outside `S` for all sufficiently small
`t > 0`.

Source: derived here. -/
theorem IsCurvilinearSector.eventually_ray_notMem {S : Set ℂ} {ζ : ℂ} {α β θ : ℝ}
    (hS : IsCurvilinearSector S ζ α β) (hθ : ∀ k : ℤ, β / 2 < |θ - α - 2 * π * k|) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ζ + t * exp (θ * I) ∉ S := by
  obtain ⟨h, r, hr, hd, hinj, rfl, h1, rfl⟩ := hS
  -- the direction `θ` lies in the open cone opposite to the sector
  obtain ⟨m, ⟨hm0, hm1⟩, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ α
  rw [zsmul_eq_mul] at hm0 hm1
  have hv : exp (θ * I) ∈ {w : ℂ | ∃ ρ θ' : ℝ, 0 < ρ ∧ |θ' - (α + π)| < (2 * π - β) / 2 ∧
      w = ρ * exp (θ' * I)} := by
    refine ⟨1, θ + m * (2 * π), one_pos, ?_, ?_⟩
    · have h2 := hθ (-m)
      have h3 := hθ (-m + 1)
      push_cast at h2 h3
      rw [abs_of_nonneg (by linarith)] at h2
      rw [abs_of_neg (by linarith)] at h3
      rw [abs_lt]
      constructor <;> linarith
    · rw [exp_eq_exp_iff_exists_int.mpr ⟨-m, ?_⟩, ofReal_one, one_mul]
      push_cast
      ring
  filter_upwards [eventually_exists_mem_cone hr hd hinj h1 (isOpen_cone (α + π) (2 * π - β))
    (mul_mem_cone _ _) hv] with t ⟨w, ⟨ρ, θ₁, hρ, hθ₁, hw⟩, hwr, hwt⟩
  rintro ⟨w', hw', hwt'⟩
  obtain rfl : w' = w := hinj (openSector_subset_ball _ _ _ hw') hwr (hwt'.trans hwt.symm)
  obtain ⟨ρ', θ₂, hρ', -, hθ₂, hw₂⟩ := hw'
  -- a point in both cones has two angles that differ by less than a full turn, but not by `0`
  rw [hw] at hw₂
  have hρρ : ρ = ρ' := by
    simpa [norm_exp_ofReal_mul_I, abs_of_pos hρ, abs_of_pos hρ'] using congrArg norm hw₂
  subst hρρ
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp
    (mul_left_cancel₀ (by exact_mod_cast hρ.ne') hw₂)
  have hn' : θ₁ = θ₂ + n * (2 * π) := by
    have := congrArg im hn
    simpa using this
  rw [abs_lt] at hθ₁ hθ₂
  have hn0 : (0 : ℝ) < n := by
    by_contra hcon
    nlinarith [Real.pi_pos]
  have hn1 : (n : ℝ) < 1 := by
    by_contra hcon
    nlinarith [Real.pi_pos]
  have : (0 : ℤ) < n := by exact_mod_cast hn0
  have : n < (1 : ℤ) := by exact_mod_cast hn1
  omega

/-- If `cos x < 0`, then `x` is within `π / 2` of `π + 2 π k` for some integer `k`. -/
private lemma exists_abs_sub_lt_of_cos_neg {x : ℝ} (hx : Real.cos x < 0) :
    ∃ k : ℤ, |x - (π + 2 * π * k)| < π / 2 := by
  obtain ⟨m, ⟨hm0, hm1⟩, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x (π / 2)
  rw [zsmul_eq_mul] at hm0 hm1
  have hcos : Real.cos (x + m * (2 * π)) < 0 := by rwa [Real.cos_add_int_mul_two_pi]
  refine ⟨-m, ?_⟩
  have hlo : π / 2 < x + m * (2 * π) := by
    refine lt_of_le_of_ne hm0 fun h ↦ ?_
    rw [← h, Real.cos_pi_div_two] at hcos
    exact lt_irrefl _ hcos
  have hhi : x + m * (2 * π) < 3 * π / 2 := by
    by_contra hcon
    have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := x + m * (2 * π) - 2 * π)
      (by linarith) (by linarith)
    rw [Real.cos_sub_two_pi] at this
    exact absurd hcos (not_lt.mpr this)
  push_cast
  rw [abs_lt]
  constructor <;> linarith

/-- For real `q`, `φ`, `ρ` and `θ`, the real part of `q e^{iφ} (ρ e^{iθ}) ^ 2` is
`q ρ ^ 2 cos (φ + 2 θ)`. -/
private lemma re_mul_exp_mul_sq (q φ ρ θ : ℝ) :
    (q * exp (φ * I) * (ρ * exp (θ * I)) ^ 2).re = q * ρ ^ 2 * Real.cos (φ + 2 * θ) := by
  have : (q * exp (φ * I) * (ρ * exp (θ * I)) ^ 2 : ℂ) =
      ((q * ρ ^ 2 : ℝ) : ℂ) * exp ((φ + 2 * θ : ℝ) * I) := by
    rw [mul_pow, ← exp_nat_mul]
    push_cast
    rw [add_mul, exp_add]
    ring_nf
  rw [this, re_ofReal_mul, exp_ofReal_mul_I_re]

/-- Let `q > 0`, let `φ` and `r` be real and let `w` be in the open disc of radius `r` about `0`.
Then `q e^{iφ} w ^ 2` has negative real part exactly when `w` is in one of the two sectors of radius
`r` and opening angle `π / 2` with bisecting directions `π / 2 - φ / 2` and `3 π / 2 - φ / 2`. -/
private lemma re_mul_sq_neg_iff {q φ r : ℝ} (hq : 0 < q) {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) :
    (q * exp (φ * I) * w ^ 2).re < 0 ↔
      w ∈ openSector (π / 2 - φ / 2) (π / 2) r ∪ openSector (3 * π / 2 - φ / 2) (π / 2) r := by
  constructor
  · intro hneg
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at hneg
    have hpolar : w = ‖w‖ * exp (arg w * I) := (norm_mul_exp_arg_mul_I w).symm
    have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hwr : ‖w‖ < r := by simpa using hw
    rw [hpolar, re_mul_exp_mul_sq] at hneg
    obtain ⟨k, hk⟩ := exists_abs_sub_lt_of_cos_neg
      (neg_of_mul_neg_right hneg (by positivity : 0 ≤ q * ‖w‖ ^ 2))
    rw [abs_lt] at hk
    -- the angle of `w`, up to a multiple `2 π m` of a full turn
    have hturn (m : ℤ) : w = ‖w‖ * exp ((arg w - m * (2 * π) : ℝ) * I) := by
      conv_lhs => rw [hpolar]
      rw [exp_eq_exp_iff_exists_int.mpr ⟨m, ?_⟩]
      push_cast
      ring
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · refine Or.inl ⟨‖w‖, arg w - m * (2 * π), hnorm, hwr, ?_, hturn m⟩
      push_cast at hk
      rw [abs_lt]
      constructor <;> linarith
    · refine Or.inr ⟨‖w‖, arg w - m * (2 * π), hnorm, hwr, ?_, hturn m⟩
      push_cast at hk
      rw [abs_lt]
      constructor <;> linarith
  · rintro (⟨ρ, θ, hρ, -, hθ, rfl⟩ | ⟨ρ, θ, hρ, -, hθ, rfl⟩)
    · rw [re_mul_exp_mul_sq]
      rw [abs_lt] at hθ
      exact mul_neg_of_pos_of_neg (by positivity)
        (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
    · rw [re_mul_exp_mul_sq]
      rw [abs_lt] at hθ
      rw [← Real.cos_sub_two_pi]
      exact mul_neg_of_pos_of_neg (by positivity)
        (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))

/-- For real `φ` and `r`, the two sectors of radius `r` and opening angle `π / 2` with bisecting
directions `π / 2 - φ / 2` and `3 π / 2 - φ / 2` are disjoint: they lie on opposite sides of a line
through `0`. -/
private lemma disjoint_openSector (φ r : ℝ) :
    Disjoint (openSector (π / 2 - φ / 2) (π / 2) r) (openSector (3 * π / 2 - φ / 2) (π / 2) r) := by
  have hre (ρ θ : ℝ) : (ρ * exp (θ * I) * exp ((φ / 2 - π / 2 : ℝ) * I)).re =
      ρ * Real.cos (θ + (φ / 2 - π / 2)) := by
    rw [mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, re_ofReal_mul, exp_ofReal_mul_I_re]
  rw [Set.disjoint_left]
  rintro _ ⟨ρ, θ, hρ, -, hθ, rfl⟩ ⟨ρ', θ', hρ', -, hθ', heq⟩
  have hcomp := hre ρ θ
  rw [heq, hre] at hcomp
  rw [abs_lt] at hθ hθ'
  have hpos : 0 < ρ * Real.cos (θ + (φ / 2 - π / 2)) :=
    mul_pos hρ (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hneg : ρ' * Real.cos (θ' + (φ / 2 - π / 2)) < 0 :=
    mul_neg_of_pos_of_neg hρ'
      (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  linarith

/-- Let `F` be analytic at `ζ` with `F ζ ≠ 0`, `deriv F ζ = 0` and `iteratedDeriv 2 F ζ ≠ 0`. Then
on some open set `t` containing `ζ` there is a function `u`, analytic at every point of `t` and
injective on `t`, with `u ζ = 0`, `deriv u ζ ^ 2 = iteratedDeriv 2 F ζ / (2 * F ζ)` and
`F z = F ζ * exp (u z ^ 2)` for `z ∈ t`. The function `u` comes from the local normal form of the
logarithm of `F / F ζ`. -/
private lemma exists_eq_mul_exp_sq {F : ℂ → ℂ} {ζ : ℂ} (hF : AnalyticAt ℂ F ζ) (hF0 : F ζ ≠ 0)
    (hF1 : deriv F ζ = 0) (hF2 : iteratedDeriv 2 F ζ ≠ 0) :
    ∃ (u : ℂ → ℂ) (t : Set ℂ), IsOpen t ∧ ζ ∈ t ∧ u ζ = 0 ∧
      deriv u ζ ^ 2 = iteratedDeriv 2 F ζ / (2 * F ζ) ∧ (∀ z ∈ t, AnalyticAt ℂ u z) ∧
      InjOn u t ∧ ∀ z ∈ t, F z = F ζ * exp (u z ^ 2) := by
  have hquot : AnalyticAt ℂ (fun z ↦ F z / F ζ) ζ := hF.div_const
  have hslit : F ζ / F ζ ∈ slitPlane := by simp [hF0]
  set L : ℂ → ℂ := fun z ↦ log (F z / F ζ)
  have hL : AnalyticAt ℂ L ζ := hquot.clog hslit
  have hLζ : L ζ = 0 := by simp [L]
  have hev : ∀ᶠ z in 𝓝 ζ, F z / F ζ ∈ slitPlane :=
    hquot.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds hslit)
  -- the first two derivatives of the logarithm at the saddle
  have hdL : deriv L =ᶠ[𝓝 ζ] fun z ↦ deriv F z / F z := by
    filter_upwards [hev, hF.eventually_analyticAt] with z hz hFz
    have hFz0 : F z ≠ 0 := fun h ↦ by simp [h] at hz
    rw [((hFz.differentiableAt.hasDerivAt.div_const (F ζ)).clog hz).deriv]
    field_simp
  have hL1 : deriv L ζ = 0 := by rw [hdL.eq_of_nhds, hF1, zero_div]
  have hL2 : iteratedDeriv 2 L ζ = iteratedDeriv 2 F ζ / F ζ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdL.deriv_eq, iteratedDeriv_succ, iteratedDeriv_one,
      (hF.deriv.differentiableAt.hasDerivAt.fun_div hF.differentiableAt.hasDerivAt hF0).deriv, hF1]
    field_simp
    ring
  have hord : analyticOrderAt (fun z ↦ L z - L ζ) ζ = (2 : ℕ) := by
    simp only [hLζ, sub_zero]
    refine (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hL).mpr ⟨fun k hk ↦ ?_, ?_⟩
    · interval_cases k
      · simpa using hLζ
      · simpa using hL1
    · rw [hL2]
      exact div_ne_zero hF2 hF0
  obtain ⟨u, t, ht, hζt, hu0, -, hua, huinj, huL⟩ :=
    hL.exists_eq_add_pow_of_analyticOrderAt_eq hord
  simp only [hLζ, zero_add] at huL
  -- compare the second derivatives of `L` and `u ^ 2`
  have hu := hua ζ hζt
  have hLu : L =ᶠ[𝓝 ζ] fun z ↦ u z ^ 2 := by
    filter_upwards [ht.mem_nhds hζt] with z hz using huL z hz
  have hdu : deriv (fun z ↦ u z ^ 2) =ᶠ[𝓝 ζ] fun z ↦ 2 * u z * deriv u z := by
    filter_upwards [ht.mem_nhds hζt] with z hz
    simpa using ((hua z hz).differentiableAt.hasDerivAt.fun_pow 2).deriv
  have hdduval : iteratedDeriv 2 L ζ = 2 * deriv u ζ ^ 2 := by
    rw [hLu.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one, hdu.deriv_eq,
      ((hu.differentiableAt.hasDerivAt.const_mul 2).fun_mul
        hu.deriv.differentiableAt.hasDerivAt).deriv, hu0]
    ring
  obtain ⟨t', ht', ht'o, hζt'⟩ := _root_.eventually_nhds_iff.mp hev
  refine ⟨u, t ∩ t', ht.inter ht'o, ⟨hζt, hζt'⟩, hu0, ?_, fun z hz ↦ hua z hz.1,
    huinj.mono inter_subset_left, fun z hz ↦ ?_⟩
  · rw [hL2] at hdduval
    field_simp at hdduval ⊢
    linear_combination -hdduval
  · rw [← huL z hz.1, exp_log (slitPlane_ne_zero (ht' z hz.2)), mul_div_cancel₀ _ hF0]

/-- **Conformal normal form at a simple saddle.** Let `F : ℂ → ℂ` be holomorphic on the open set `s`
and let `ζ ∈ s` be a simple saddle of `|F|`, that is, a saddle of multiplicity `1`: `F ζ ≠ 0`, the
first derivative of `F` vanishes at `ζ` and the second does not. Let `N` be a neighbourhood of `ζ`.
Then there are a radius `r > 0` and a map `h`, holomorphic and injective on the open disc of radius
`r` about `0` and mapping it into `N ∩ s`, with `h 0 = ζ`, `deriv h 0 = 1` and
`F (h w) = F ζ * exp (c * w ^ 2)` for `‖w‖ < r`, where `c = F''(ζ) / (2 F(ζ))`.

Source: derived here from the local normal form of a holomorphic function. -/
theorem exists_chart_eq_mul_exp_sq_of_simple_saddle {F : ℂ → ℂ} {s : Set ℂ} {ζ : ℂ}
    (hζ : (IsHolomorphicModulusSaddle F s ζ 1).1) {N : Set ℂ} (hN : N ∈ 𝓝 ζ) :
    ∃ (h : ℂ → ℂ) (r : ℝ), 0 < r ∧ DifferentiableOn ℂ h (ball 0 r) ∧ InjOn h (ball 0 r) ∧
      h '' ball 0 r ⊆ N ∩ s ∧ h 0 = ζ ∧ deriv h 0 = 1 ∧
      ∀ w ∈ ball (0 : ℂ) r, F (h w) = F ζ * exp (iteratedDeriv 2 F ζ / (2 * F ζ) * w ^ 2) := by
  obtain ⟨hs, hζs, hF, -, hF0, hvan, hF2⟩ := (IsHolomorphicModulusSaddle F s ζ 1).2.1 hζ
  obtain ⟨u, t, ht, hζt, hu0, hu1, hua, huinj, huF⟩ := exists_eq_mul_exp_sq
    (hF.analyticAt (hs.mem_nhds hζs)) hF0 (by simpa using hvan 1 le_rfl le_rfl) hF2
  have hc : deriv u ζ ≠ 0 := fun h ↦ div_ne_zero hF2 (mul_ne_zero two_ne_zero hF0)
    (by rw [← hu1, h, zero_pow two_ne_zero])
  -- invert `u` on a small neighbourhood of the saddle, then rescale to get derivative `1`
  set V := t ∩ (interior N ∩ s)
  have hV : IsOpen V := ht.inter (isOpen_interior.inter hs)
  have hζV : ζ ∈ V := ⟨hζt, mem_interior_iff_mem_nhds.mpr hN, hζs⟩
  have hud : DifferentiableOn ℂ u V := fun z hz ↦
    (hua z hz.1).differentiableAt.differentiableWithinAt
  have huV : InjOn u V := huinj.mono inter_subset_left
  have himage : IsOpen (u '' V) := Complex.isOpen_image_of_injOn hV hud huV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp himage 0 ⟨ζ, hζV, hu0⟩
  set g := invFunOn u V
  have hgζ : g 0 = ζ := by
    rw [← hu0]
    exact huV.leftInvOn_invFunOn hζV
  have hcr {w : ℂ} (hw : w ∈ ball (0 : ℂ) (ε / ‖deriv u ζ‖)) : deriv u ζ * w ∈ u '' V := by
    refine hball ?_
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, mul_comm]
    exact (lt_div_iff₀ (norm_pos_iff.mpr hc)).mp hw
  refine ⟨fun w ↦ g (deriv u ζ * w), ε / ‖deriv u ζ‖, div_pos hε (norm_pos_iff.mpr hc),
    fun w hw ↦ ?_, fun w hw w' hw' hww' ↦ ?_, ?_, by simpa using hgζ, ?_, fun w hw ↦ ?_⟩
  · obtain ⟨z, hz, hzw⟩ := hcr hw
    have hd : DifferentiableAt ℂ g (deriv u ζ * w) := by
      rw [← hzw]
      exact (Complex.hasDerivAt_invFunOn hV hud huV hz).differentiableAt
    exact (hd.comp w (by fun_prop)).differentiableWithinAt
  · have := congrArg u hww'
    rw [invFunOn_eq (hcr hw), invFunOn_eq (hcr hw')] at this
    exact mul_left_cancel₀ hc this
  · rintro _ ⟨w, hw, rfl⟩
    have := invFunOn_mem (hcr hw)
    exact ⟨interior_subset this.2.1, this.2.2⟩
  · have hd := Complex.hasDerivAt_invFunOn hV hud huV hζV
    rw [hu0, ← mul_zero (deriv u ζ)] at hd
    have hdg := hd.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul (deriv u ζ))
    simpa [hc, g, Function.comp_def] using hdg.deriv
  · rw [huF _ (invFunOn_mem (hcr hw)).1, invFunOn_eq (hcr hw), mul_pow, hu1]

/-- **Descending sectors at a simple saddle.** Let `F : ℂ → ℂ` be holomorphic on the open set `s`
and let `ζ ∈ s` be a simple saddle of `|F|`, that is, a saddle of multiplicity `1`: `F ζ ≠ 0`, the
first derivative of `F` vanishes at `ζ` and the second does not. Let `q > 0` and `φ` be real numbers
with `F''(ζ) / (2 F(ζ)) = q e^{iφ}`. Then near `ζ` the region `|F z| < |F ζ|` consists of two
curvilinear sectors with vertex `ζ`: every neighbourhood `N` of `ζ` contains an open set `U ⊆ s`
with `ζ ∈ U` such that `{z ∈ U | |F z| < |F ζ|}` is the union of two disjoint sets, each a
curvilinear sector with vertex `ζ` and opening angle `π / 2`. Their bisecting tangent directions are
`π / 2 - φ / 2` and `3 π / 2 - φ / 2`, measured from the positive real direction at `ζ`.

Here a curvilinear sector is the image of a straight open sector with vertex `0` under a map that is
holomorphic and injective on a disc about `0`, sends `0` to `ζ` and has derivative `1` at `0`
(`IsCurvilinearSector`).

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§VIII.1, Eq. (2), pp. 543–544, and
the descending-sector clause of Theorem VIII.1, p. 545)][flajolet2009analytic] (not read;
unverified). The definition of a curvilinear sector by a conformal chart is fixed here. -/
theorem exists_two_descending_sectors_of_simple_saddle {F : ℂ → ℂ} {s : Set ℂ} {ζ : ℂ}
    (hζ : (IsHolomorphicModulusSaddle F s ζ 1).1) {q φ : ℝ} (hq : 0 < q)
    (hφ : iteratedDeriv 2 F ζ / (2 * F ζ) = q * exp (φ * I)) {N : Set ℂ} (hN : N ∈ 𝓝 ζ) :
    ∃ U ⊆ N ∩ s, IsOpen U ∧ ζ ∈ U ∧ ∃ S₁ S₂ : Set ℂ,
      {z ∈ U | ‖F z‖ < ‖F ζ‖} = S₁ ∪ S₂ ∧ Disjoint S₁ S₂ ∧
      IsCurvilinearSector S₁ ζ (π / 2 - φ / 2) (π / 2) ∧
      IsCurvilinearSector S₂ ζ (3 * π / 2 - φ / 2) (π / 2) := by
  have hF0 : F ζ ≠ 0 := ((IsHolomorphicModulusSaddle F s ζ 1).2.1 hζ).2.2.2.2.1
  obtain ⟨h, r, hr, hd, hinj, hsub, h0, h1, hF⟩ :=
    exists_chart_eq_mul_exp_sq_of_simple_saddle hζ hN
  have hlt {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) : ‖F (h w)‖ < ‖F ζ‖ ↔
      w ∈ openSector (π / 2 - φ / 2) (π / 2) r ∪ openSector (3 * π / 2 - φ / 2) (π / 2) r := by
    rw [hF w hw, hφ, norm_mul, norm_exp, mul_lt_iff_lt_one_right (norm_pos_iff.mpr hF0),
      Real.exp_lt_one_iff, re_mul_sq_neg_iff hq hw]
  refine ⟨h '' ball 0 r, hsub, Complex.isOpen_image_of_injOn isOpen_ball hd hinj,
    ⟨0, mem_ball_self hr, h0⟩, h '' openSector (π / 2 - φ / 2) (π / 2) r,
    h '' openSector (3 * π / 2 - φ / 2) (π / 2) r, ?_, ?_,
    ⟨h, r, hr, hd, hinj, h0, h1, rfl⟩, ⟨h, r, hr, hd, hinj, h0, h1, rfl⟩⟩
  · rw [← image_union]
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      exact mem_image_of_mem h ((hlt hw).mp hz)
    · rintro ⟨w, hw, rfl⟩
      have hwr : w ∈ ball (0 : ℂ) r :=
        union_subset (openSector_subset_ball _ _ _) (openSector_subset_ball _ _ _) hw
      exact ⟨mem_image_of_mem h hwr, (hlt hwr).mpr hw⟩
  · exact (disjoint_openSector φ r).image hinj (openSector_subset_ball _ _ _)
      (openSector_subset_ball _ _ _)

end MathlibExt.Analysis.Complex
