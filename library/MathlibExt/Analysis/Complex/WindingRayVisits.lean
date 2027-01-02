/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Angular integrals and repeated visits to a ray

A loop may traverse one circle many times while meeting a ray in just one image point.
Counting parameter values instead distinguishes the traversals.
-/

public section

open Set Real Complex Function MeasureTheory
open scoped ContDiff

namespace WindingRayVisits

/-- **Angular line integral of a parametrized plane curve.**
For $z(t)=x(t)+iy(t)$ on $[a,b]$, the integral is that of
$(-y(t)x'(t)+x(t)y'(t))/(x(t)^2+y(t)^2)$ with respect to $t$. On a smooth curve avoiding
zero this is the integral of the angular one-form. The interval integral is oriented; a
missing derivative or division by zero is assigned zero, as is a nonintegrable integral.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Exercise
9.3.10, p. 90, uses the angular one-form on the punctured plane. The total interval-integral
convention is used here. -/
noncomputable def angularIntegral (z : ℝ → ℂ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (-(z t).im * deriv (fun s => (z s).re) t + (z t).re * deriv (fun s => (z s).im) t)
    / ((z t).re ^ 2 + (z t).im ^ 2)

/-- **Angular integral of a curve in polar coordinates.**
Let $\rho$ and $\theta$ be continuously differentiable real functions, with $\rho$ positive
between $a$ and $b$, including the endpoints. For the curve $z(t)=\rho(t)e^{i\theta(t)}$, the
angular integral from $a$ to $b$ is $\theta(b)-\theta(a)$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Exercise
9.3.10, p. 90, poses a closed-path integral question. The formula for a specified real angle
and a variable radius is derived here. -/
theorem angularIntegral_polar {ρ θ : ℝ → ℝ} {a b : ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hθ : ContDiff ℝ 1 θ) (hpos : ∀ t ∈ uIcc a b, 0 < ρ t) :
    angularIntegral (fun t => circleMap 0 (ρ t) (θ t)) a b = θ b - θ a := by
  have dρ (t) := (hρ.differentiable one_ne_zero t).hasDerivAt
  have dθ (t) := (hθ.differentiable one_ne_zero t).hasDerivAt
  unfold angularIntegral
  simp_rw [circleMap_zero_re, circleMap_zero_im]
  calc _ = ∫ t in a..b, deriv θ t := by
         apply intervalIntegral.integral_congr; intro t ht
         dsimp only
         rw [((dρ t).fun_mul (dθ t).cos).deriv, ((dρ t).fun_mul (dθ t).sin).deriv]
         have hh := Real.sin_sq_add_cos_sq (θ t)
         have den : (ρ t * Real.cos (θ t)) ^ 2 + (ρ t * Real.sin (θ t)) ^ 2 = ρ t ^ 2 := by
           linear_combination (ρ t) ^ 2 * hh
         rw [den, div_eq_iff (pow_ne_zero 2 (hpos t ht).ne')]
         linear_combination (ρ t) ^ 2 * deriv θ t * hh
       _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dθ t)
         ((hθ.continuous_deriv le_rfl).intervalIntegrable a b)

private theorem increasing_visits {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn θ (Icc a b))
    (n : ℕ) (α : ℝ) (hturn : θ a + n * (2 * π) ≤ θ b) :
    ∃ τ : Fin n → ℝ, Injective τ ∧ ∀ j, τ j ∈ Ioc a b ∧
      circleMap 0 1 (θ (τ j)) = circleMap 0 1 α := by
  let k := ⌊(θ a - α) / (2 * π)⌋
  have hlo : α + (k : ℝ) * (2 * π) ≤ θ a := by
    have H := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((θ a - α) / (2 * π))); linarith
  have hhi : θ a < α + ((k : ℝ) + 1) * (2 * π) := by
    have H := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((θ a - α) / (2 * π)))
    linarith
  let m (j : Fin n) : ℤ := k + 1 + (j : ℕ)
  let l (j : Fin n) : ℝ := α + (m j : ℝ) * (2 * π)
  have hr (j : Fin n) : θ a < l j ∧ l j ≤ θ b := by
    have hj : (1 : ℝ) + (j : ℕ) ≤ n := by exact_mod_cast (show 1 + j.val ≤ n by omega)
    dsimp [l, m]; push_cast
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ ((j : ℕ) : ℝ) by positivity) Real.two_pi_pos.le]
    · nlinarith [mul_le_mul_of_nonneg_right hj Real.two_pi_pos.le]
  have ex (j : Fin n) := intermediate_value_Icc hab hc ⟨(hr j).1.le, (hr j).2⟩
  choose τ hmem hval using ex
  refine ⟨τ, fun i j he => ?_, fun j => ⟨⟨?_, (hmem j).2⟩, ?_⟩⟩
  · have H : l i = l j := (hval i).symm.trans (he ▸ hval j)
    have hm : m i = m j := by exact_mod_cast (mul_right_cancel₀ Real.two_pi_pos.ne'
      (add_left_cancel H) : (m i : ℝ) = (m j : ℝ))
    apply Fin.ext; dsimp [m] at hm; omega
  · exact lt_of_le_of_ne (hmem j).1 fun h => (hr j).1.ne (h ▸ hval j)
  · rw [hval j]; exact (periodic_circleMap 0 1).int_mul (m j) α

/-- **The parameter-visit bound for a closed polar curve.**
Let $a\le b$, and let a closed curve have a $C^1$ polar parametrization
$z(t)=\rho(t)e^{i\theta(t)}$ with $\rho>0$ on $[a,b]$. Its angular integral is $2\pi k$ for
some integer $k$. For every prescribed angle $\alpha$ there are at least $|k|$ distinct times
in $(a,b]$ at which the curve points in direction $e^{i\alpha}$, in either orientation.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Exercise
9.3.10, p. 90, asks for a bound using distinct intersection points of the image. This version
for a given smooth polar parametrization counts parameter visits instead and is derived here. -/
theorem closed_polar_visits {ρ θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hρ : ContDiff ℝ 1 ρ)
    (hθ : ContDiff ℝ 1 θ) (hp : ∀ t ∈ uIcc a b, 0 < ρ t)
    (hc : circleMap 0 (ρ a) (θ a) = circleMap 0 (ρ b) (θ b)) :
    ∃ k : ℤ, angularIntegral (fun t => circleMap 0 (ρ t) (θ t)) a b = k * (2 * π) ∧
      ∀ α : ℝ, ∃ τ : Fin k.natAbs → ℝ, Injective τ ∧ ∀ j, τ j ∈ Ioc a b ∧
        circleMap 0 1 (θ (τ j)) = circleMap 0 1 α := by
  have ha := hp a left_mem_uIcc
  have hb := hp b right_mem_uIcc
  have heq : ρ a = ρ b := by
    simpa only [norm_circleMap_zero, abs_of_pos ha, abs_of_pos hb] using congrArg norm hc
  rw [heq] at hc
  obtain ⟨k, hk⟩ := (circleMap_eq_circleMap_iff 0 hb.ne').mp hc.symm
  have hd : θ b = θ a + (k : ℝ) * (2 * π) := by
    simpa [Complex.add_im, Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
  refine ⟨k, by rw [angularIntegral_polar hρ hθ hp, hd]; ring, fun α => ?_⟩
  rcases le_total 0 k with h | h
  · apply increasing_visits hab hθ.continuous.continuousOn k.natAbs α
    have hk' : (k.natAbs : ℝ) = k := by
      simpa only [Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) (show (k.natAbs : ℤ) = k by omega)
    rw [hk', hd]
  · have hm : (k.natAbs : ℝ) = -k := by
      simpa only [Int.cast_natCast, Int.cast_neg] using
        congrArg ((↑) : ℤ → ℝ) (show (k.natAbs : ℤ) = -k by omega)
    obtain ⟨τ, hi, H⟩ := increasing_visits (θ := fun t => -θ t) hab hθ.continuous.neg.continuousOn
      k.natAbs (-α) (by rw [hm, hd]; linarith)
    refine ⟨τ, hi, fun j => ⟨(H j).1, ?_⟩⟩
    apply inv_injective
    simpa only [circleMap_zero_inv, inv_one] using (H j).2

/-- **One ray point permits arbitrarily large angular integrals.**
For each positive integer $n$, the unit circle parametrized by $z(t)=e^{it}$ on $[0,2\pi n]$
is closed, smooth and regular, avoids the origin, and meets the nonpositive real ray in exactly
$\{-1\}$. Its angular integral is $2\pi n$. Thus counting distinct image points on that ray
cannot bound the number of turns for the closed paths allowed here.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Exercise
9.3.10, p. 90, poses an image-point bound for a closed piecewise smooth path. The repeated
circle is a counterexample to that bound as stated; the computation is derived here. -/
theorem repeated_circle (n : ℕ) (hn : 0 < n) :
    let γ := circleMap (0 : ℂ) 1
    let b := (n : ℝ) * (2 * π)
    γ 0 = γ b ∧ ContDiff ℝ ∞ γ ∧ (∀ t, γ t ≠ 0 ∧ deriv γ t ≠ 0) ∧
      {z : ℂ | z.re ≤ 0 ∧ z.im = 0} ∩ γ '' Icc 0 b = {-1} ∧
      angularIntegral γ 0 b = b := by
  dsimp only
  refine ⟨((periodic_circleMap 0 1).nat_mul_eq n).symm, contDiff_circleMap ..,
    fun _ => ⟨circleMap_ne_center one_ne_zero, deriv_circleMap_ne_zero one_ne_zero⟩, ?_, ?_⟩
  · ext z; constructor
    · rintro ⟨⟨hre, him⟩, t, -, rfl⟩
      apply Complex.ext
      · have h := Real.sin_sq_add_cos_sq t
        rw [circleMap_zero_re, one_mul] at hre ⊢; rw [circleMap_zero_im, one_mul] at him
        simp only [Complex.neg_re, Complex.one_re]; nlinarith [him]
      · simpa using him
    · rintro rfl
      refine ⟨by norm_num, π, ⟨Real.pi_pos.le, ?_⟩, ?_⟩
      · have H : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [mul_le_mul_of_nonneg_right H Real.two_pi_pos.le, Real.pi_pos]
      · apply Complex.ext <;> simp [circleMap_zero_im, circleMap_zero_re]
  · simpa using angularIntegral_polar (ρ := fun _ => 1) (θ := id) (a := 0)
      (b := (n : ℝ) * (2 * π)) contDiff_const contDiff_id (by simp)

end WindingRayVisits
