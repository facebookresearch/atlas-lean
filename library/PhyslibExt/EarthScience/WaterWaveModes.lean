/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PhyslibExt.EarthScience.SurfaceGravityWaves

/-!
# Water waves over a horizontal bed

Standing gravity waves in a tank and travelling capillary–gravity waves share a depth profile.

## i. Overview

Height increases upwards from the bed at `-H` to the undisturbed surface at `0`. The velocity
is the gradient of the potential. The normalised hyperbolic cosine has slope `k tanh(kH)` at
the surface. In a tank this slope fixes the time scale of a standing mode. With surface
tension the same slope enters the dispersion law, but curvature changes the restoring force.

## ii. Key results

* `EarthScience.rectangular_tank_sloshing` verifies the classical standing modes.
* `EarthScience.capillary_gravity_dispersion` derives a necessary condition on frequency.

## iii. Table of contents

* A. Standing waves in a rectangular tank
* B. Capillary–gravity dispersion in finite depth

## iv. References

* [H. Lamb, *Hydrodynamics* (6th ed., 1932, Dover printing 1945,
  Arts. 190, 228, 257)][lamb1932hydrodynamics] (not read; unverified).
* D. Tong, *Fluid Mechanics*, Cambridge lecture notes, 10 June 2026,
  §§4.1.2–4.1.3 (not read; unverified).
* [J. W. M. Bush, *Water Waves* (MIT 18.357, Fall 2010, lecture 19,
  p. 78)][bush2010waterwaves] (not read; unverified).
-/

public section

open Real Set

namespace EarthScience

private lemma depthProfile_surface_slope (k H : ℝ) :
    HasDerivAt (fun z => cosh (k * (z + H)) / cosh (k * H)) (k * tanh (k * H)) 0 := by
  refine ((((hasDerivAt_id' (0 : ℝ)).add_const H).const_mul k).cosh.div_const _).congr_deriv ?_
  rw [zero_add, mul_one, tanh_eq_sinh_div_cosh, mul_comm (sinh _) k, mul_div_assoc]

/-! ## A. Standing waves in a rectangular tank -/

/-- **Standing waves in a rectangular tank.** Take positive length `L`, width `B`, depth `H`
and gravity `g`. For natural indices `n,m` not both zero, put `p = nπ/L`, `q = mπ/B`,
`F = cos(px) cos(qy)`, `k = π √(n²/L² + m²/B²)` and `ω = √(gk tanh(kH))`. For `m = 0`,
`n` is positive and `k = nπ/L`. The elevation `a F cos(ωt)` and potential
`−(ga/ω) cosh(k(z+H))/cosh(kH) F sin(ωt)` solve the linearised problem at every real time.
The nonzero amplitude restriction selects nontrivial modes; the checks also work at zero.

Both fields are jointly C¹ up to the edges. The potential is spatially C² and harmonic in
the open box, with zero normal velocity on all five rigid faces. At the top, `ηₜ = φ_z`
and `φₜ = −gη`. The displayed functions extend smoothly across the faces, so their ordinary
derivatives there give the interior traces. Lean returns zero for division by zero, square
roots of negative reals and `deriv` at a point of nondifferentiability; none occurs here.
The verification with these sign and trace conventions is derived here.

Source: [H. Lamb, *Hydrodynamics* (6th ed., Art. 257, (1)–(5), pp. 440–441;
Art. 190, (1)–(4), p. 284; Art. 228, (4)–(8), pp. 364–365 and the end walls,
p. 366)][lamb1932hydrodynamics] (not read; unverified). -/
theorem rectangular_tank_sloshing {L B H g a : ℝ} (hL : 0 < L) (hB : 0 < B) (hH : 0 < H)
    (hg : 0 < g) (n m : ℕ) (hnm : n ≠ 0 ∨ m ≠ 0) (_ha : a ≠ 0) :
    let p := n * π / L
    let q := m * π / B
    let F (x y : ℝ) := cos (p * x) * cos (q * y)
    let k := π * √((n : ℝ) ^ 2 / L ^ 2 + (m : ℝ) ^ 2 / B ^ 2)
    let ω := √(g * k * tanh (k * H))
    let V (z : ℝ) := cosh (k * (z + H)) / cosh (k * H)
    let η (x y t : ℝ) := a * F x y * cos (ω * t)
    let φ (x y z t : ℝ) := -(g * a) / ω * V z * F x y * sin (ω * t)
    (m = 0 → 0 < n ∧ k = n * π / L) ∧
    ContDiffOn ℝ 1 (fun u : ℝ × ℝ × ℝ => η u.1 u.2.1 u.2.2) (Icc 0 L ×ˢ Icc 0 B ×ˢ univ) ∧
    ContDiffOn ℝ 1 (fun u : ℝ × ℝ × ℝ × ℝ => φ u.1 u.2.1 u.2.2.1 u.2.2.2)
      (Icc 0 L ×ˢ Icc 0 B ×ˢ Icc (-H) 0 ×ˢ univ) ∧
    (∀ t, ContDiffOn ℝ 2 (fun u : ℝ × ℝ × ℝ => φ u.1 u.2.1 u.2.2 t)
      (Ioo 0 L ×ˢ Ioo 0 B ×ˢ Ioo (-H) 0)) ∧
    (∀ x ∈ Ioo 0 L, ∀ y ∈ Ioo 0 B, ∀ z ∈ Ioo (-H) 0, ∀ t,
      deriv (deriv (fun u => φ u y z t)) x + deriv (deriv (fun u => φ x u z t)) y +
        deriv (deriv (fun u => φ x y u t)) z = 0) ∧
    (∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 B, ∀ t, HasDerivAt (fun z => φ x y z t) 0 (-H) ∧
      HasDerivAt (η x y) (deriv (fun z => φ x y z t) 0) t ∧ HasDerivAt (φ x y 0) (-g * η x y t) t) ∧
    (∀ y ∈ Icc 0 B, ∀ z ∈ Icc (-H) 0, ∀ t,
      HasDerivAt (fun x => φ x y z t) 0 0 ∧ HasDerivAt (fun x => φ x y z t) 0 L) ∧
    (∀ x ∈ Icc 0 L, ∀ z ∈ Icc (-H) 0, ∀ t,
      HasDerivAt (fun y => φ x y z t) 0 0 ∧ HasDerivAt (fun y => φ x y z t) 0 B) := by
  intro p q F k ω V η φ
  have hrad : 0 < (n : ℝ) ^ 2 / L ^ 2 + (m : ℝ) ^ 2 / B ^ 2 := by
    rcases hnm with hn | hm
    · have := Nat.pos_of_ne_zero hn
      positivity
    · have := Nat.pos_of_ne_zero hm
      positivity
  have hk : 0 < k := mul_pos pi_pos (sqrt_pos.mpr hrad)
  have hk₂ : k ^ 2 = p ^ 2 + q ^ 2 := by
    unfold k p q
    rw [mul_pow, sq_sqrt hrad.le, div_pow, div_pow, mul_pow, mul_pow]
    ring
  have ht : 0 < tanh (k * H) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr (mul_pos hk hH)) (cosh_pos _)
  have hω : 0 < ω := sqrt_pos.mpr (by positivity)
  have hω₂ : ω ^ 2 = g * k * tanh (k * H) := sq_sqrt (by positivity)
  have hd (r u : ℝ) : HasDerivAt (fun v => r * v) r u := by
    simpa only [mul_one] using (hasDerivAt_id' u).const_mul r
  let A := -(g * a) / ω
  have dx (x y z t : ℝ) := ((((hd p x).cos.mul_const (cos (q * y))).const_mul
    (A * V z)).mul_const (sin (ω * t)))
  have dy (x y z t : ℝ) := ((((hd q y).cos.const_mul (cos (p * x))).const_mul
    (A * V z)).mul_const (sin (ω * t)))
  have dh (z : ℝ) : HasDerivAt (fun u => k * (u + H)) k z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).add_const H).const_mul k
  have dz (x y z t : ℝ) := ((((dh z).cosh.div_const (cosh (k * H))).const_mul A).mul_const
    (F x y)).mul_const (sin (ω * t))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    refine ⟨Nat.pos_of_ne_zero (hnm.resolve_right (not_not.mpr hm)), ?_⟩
    unfold k
    rw [hm, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, ← div_pow,
      sqrt_sq (by positivity)]
    ring
  · apply ContDiff.contDiffOn
    unfold η F
    fun_prop
  · apply ContDiff.contDiffOn
    unfold φ V F
    fun_prop
  · intro t
    apply ContDiff.contDiffOn
    unfold φ V F
    fun_prop
  · intro x _ y _ z _ t
    have hxx : deriv (deriv (fun u => φ u y z t)) x = -(p ^ 2) * φ x y z t := by
      rw [funext fun u => (dx u y z t).deriv]
      refine (((((hd p x).sin.neg.mul_const p).mul_const (cos (q * y))).const_mul
        (A * V z)).mul_const (sin (ω * t))).deriv.trans ?_
      unfold φ F A
      ring
    have hyy : deriv (deriv (fun u => φ x u z t)) y = -(q ^ 2) * φ x y z t := by
      rw [funext fun u => (dy x u z t).deriv]
      refine (((((hd q y).sin.neg.mul_const q).const_mul (cos (p * x))).const_mul
        (A * V z)).mul_const (sin (ω * t))).deriv.trans ?_
      unfold φ F A
      ring
    have hzz : deriv (deriv (fun u => φ x y u t)) z = k ^ 2 * φ x y z t := by
      rw [funext fun u => (dz x y u t).deriv]
      refine ((((((dh z).sinh.mul_const k).div_const (cosh (k * H))).const_mul A).mul_const
        (F x y)).mul_const (sin (ω * t))).deriv.trans ?_
      unfold φ V A
      ring
    rw [hxx, hyy, hzz, hk₂]
    ring
  · intro x _ y _ t
    refine ⟨(dz x y (-H) t).congr_deriv (by simp), ?_, ?_⟩
    · have hs := (((depthProfile_surface_slope k H).const_mul A).mul_const (F x y)).mul_const
        (sin (ω * t))
      refine ((hd ω t).cos.const_mul (a * F x y)).congr_deriv ?_
      have hA : A * (k * tanh (k * H)) = -a * ω := by
        unfold A
        rw [div_mul_eq_mul_div, div_eq_iff hω.ne']
        linear_combination a * hω₂
      rw [hs.deriv, hA]
      ring
    · refine ((hd ω t).sin.const_mul (A * V 0 * F x y)).congr_deriv ?_
      have hV : V 0 = 1 := by simp [V, (cosh_pos _).ne']
      have hA : A * ω = -(g * a) := div_mul_cancel₀ _ hω.ne'
      rw [hV, mul_one]
      unfold η
      linear_combination F x y * cos (ω * t) * hA
  · intro y _ z _ t
    have hp : p * L = n * π := div_mul_cancel₀ _ hL.ne'
    exact ⟨(dx 0 y z t).congr_deriv (by simp), (dx L y z t).congr_deriv (by simp [hp])⟩
  · intro x _ z _ t
    have hq : q * B = m * π := div_mul_cancel₀ _ hB.ne'
    exact ⟨(dy x 0 z t).congr_deriv (by simp), (dy x B z t).congr_deriv (by simp [hq])⟩

/-! ## B. Capillary–gravity dispersion in finite depth -/

/-- **Capillary–gravity dispersion in finite depth.** For positive gravity `g`, depth `H`,
density `ρ`, tension `γ`, wavenumber `k` and frequency `ω`, suppose `η = a cos(kx − ωt)`
with `a ≠ 0` and `φ = b cosh(k(z+H))/cosh(kH) sin(kx − ωt)` solve the linearised problem
with no transverse variation. Both fields are jointly C¹ up to the boundary, the potential
is spatially C² and harmonic inside, and its bed slope vanishes. At `z = 0`, `ηₜ = φ_z`
and `φₜ = (γ/ρ)ηₓₓ − gη`. Then `ω² = gk(1 + ℓ²k²)tanh(kH)` for `ℓ = √(γ/(ρg))`.

Derived here from the surface conditions alone; the elimination does not need positivity
of depth or frequency. Real division at zero, `sqrt` for negative inputs and `deriv` where
not differentiable give zero in Lean. The denominators and radicand here are positive and
the smooth mode formulas give the interior traces by ordinary differentiation.

Source: D. Tong, *Fluid Mechanics*, Cambridge lecture notes, 10 June 2026, §4.1.2, (4.9)–(4.10)
and depth profile, pp. 115–117; §4.1.3, (4.20)–(4.24), pp. 122–123 (not read; unverified).
[J. W. M. Bush, *Water Waves* (MIT 18.357, Fall 2010, lecture 19, surface conditions and
(19.4), p. 78)][bush2010waterwaves] (not read; unverified). -/
theorem capillary_gravity_dispersion {g H ρ γ k ω a b : ℝ} (hg : 0 < g) (_hH : 0 < H)
    (hρ : 0 < ρ) (hγ : 0 < γ) (hk : 0 < k) (_hω : 0 < ω) (ha : a ≠ 0)
    (hmode :
      let θ (x t : ℝ) := k * x - ω * t
      let η (x t : ℝ) := a * cos (θ x t)
      let φ (x z t : ℝ) := b * (cosh (k * (z + H)) / cosh (k * H)) * sin (θ x t)
      ContDiff ℝ 1 (fun u : ℝ × ℝ => η u.1 u.2) ∧
      ContDiffOn ℝ 1 (fun u : ℝ × ℝ × ℝ => φ u.1 u.2.1 u.2.2) (univ ×ˢ Icc (-H) 0 ×ˢ univ) ∧
      (∀ t, ContDiffOn ℝ 2 (fun u : ℝ × ℝ => φ u.1 u.2 t) (univ ×ˢ Ioo (-H) 0)) ∧
      (∀ x z t : ℝ, z ∈ Ioo (-H) 0 →
        deriv (deriv (fun u => φ u z t)) x + deriv (deriv (fun u => φ x u t)) z = 0) ∧
      (∀ x t, HasDerivAt (fun z => φ x z t) 0 (-H)) ∧
      (∀ x t, HasDerivAt (η x) (deriv (fun z => φ x z t) 0) t ∧
        HasDerivAt (φ x 0) (γ / ρ * deriv (deriv (fun u => η u t)) x - g * η x t) t)) :
    let ℓ := √(γ / (ρ * g))
    ω ^ 2 = g * k * (1 + ℓ ^ 2 * k ^ 2) * tanh (k * H) := by
  intro ℓ
  obtain ⟨-, -, -, -, -, hs⟩ := hmode
  have dt (x : ℝ) := ((hasDerivAt_id' (0 : ℝ)).const_mul ω).const_sub (k * x)
  -- At a quarter wavelength the kinematic equation isolates the sine coefficient.
  have hkin : ω * a = k * tanh (k * H) * b := by
    let X := π / 2 / k
    have hX : k * X = π / 2 := by unfold X; field_simp
    have dz := ((depthProfile_surface_slope k H).const_mul b).mul_const (sin (k * X - ω * 0))
    have he := ((dt X).cos.const_mul a).unique (hs X 0).1
    rw [dz.deriv] at he
    simpa [hX, mul_comm] using he
  -- At phase zero the curvature term adds γ k² / ρ to the effective gravity.
  have hdyn : ω * b = (g + γ / ρ * k ^ 2) * a := by
    have dx (x : ℝ) := (hasDerivAt_id' x).const_mul k
    have hxx : deriv (deriv (fun u => a * cos (k * u - ω * 0))) 0 = -(a * k ^ 2) := by
      have hphase (u : ℝ) : k * u - ω * 0 = k * u := by simp
      simp only [hphase]
      rw [funext fun u => ((dx u).cos.const_mul a).deriv]
      refine (((dx 0).sin.neg.mul_const (k * 1)).const_mul a).deriv.trans ?_
      simp only [mul_zero, cos_zero]
      ring
    have he := ((dt 0).sin.const_mul (b * (cosh (k * (0 + H)) / cosh (k * H)))).unique
      (hs 0 0).2
    rw [hxx] at he
    simp [(cosh_pos _).ne'] at he
    linear_combination -he
  rw [dispersion_from_surface_conditions ω _ k H a b ha hkin hdyn]
  unfold ℓ
  rw [sq_sqrt (by positivity)]
  field_simp

end EarthScience
