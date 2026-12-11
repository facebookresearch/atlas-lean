/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.DiscPlaneWave
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The disc Laplacian on horocyclic plane waves

In Cartesian coordinates the logarithm of the Poisson kernel has squared Euclidean gradient
`4/(1−|z|²)²` and Euclidean Laplacian `−4/(1−|z|²)²`. These identities give the complex
spectral parameter without imposing a square-integrability condition on the wave itself.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Complex.UnitDisc

/-- For a complex-valued function on the plane and `z=x+iy` in the open disc, the curvature
`−1` disc Laplacian is `(1−x²−y²)²/4` times the sum of the second real partial derivatives.
The differential-operator interpretation applies to twice differentiable functions; `deriv`
has Mathlib's totalized meaning elsewhere.
Sources: P. Chossat (2020), §5.1 immediately before Proposition 3,
doi:10.1186/s13408-020-0079-y. -/
def discLaplacian (f : ℂ → ℂ) (z : UnitDisc) : ℂ :=
  (((1 - z.re ^ 2 - z.im ^ 2) ^ 2 / 4 : ℝ) : ℂ) *
    (deriv (deriv (fun t : ℝ ↦ f ⟨t, z.im⟩)) z.re +
      deriv (deriv (fun t : ℝ ↦ f ⟨z.re, t⟩)) z.im)

private def lineWave (c : ℂ) (a u d t : ℝ) : ℂ :=
  exp (c * Real.log ((a - t ^ 2) / ((t - u) ^ 2 + d)))

private def slope (A B t u : ℝ) : ℝ := -2 * t / A - 2 * (t - u) / B

private def curvature (A B t u : ℝ) : ℝ :=
  -2 / A - 4 * t ^ 2 / A ^ 2 - 2 / B + 4 * (t - u) ^ 2 / B ^ 2

private theorem num_hasDeriv (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a - s ^ 2) (-2 * t) t := by
  exact ((hasDerivAt_id t).pow 2 |>.const_sub a).congr_deriv (by simp)

private theorem den_hasDeriv (u d t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - u) ^ 2 + d) (2 * (t - u)) t := by
  simpa using (((hasDerivAt_id t).sub_const u).pow 2).add_const d

private theorem lineWave_hasDeriv (c : ℂ) (a u d t : ℝ)
    (hA : a - t ^ 2 ≠ 0) (hB : (t - u) ^ 2 + d ≠ 0) :
    HasDerivAt (lineWave c a u d)
      (lineWave c a u d t * (c * slope (a - t ^ 2) ((t - u) ^ 2 + d) t u)) t := by
  have h := ((num_hasDeriv a t).fun_div (den_hasDeriv u d t) hB).log (div_ne_zero hA hB)
  have h' : HasDerivAt (fun s : ℝ ↦ Real.log ((a - s ^ 2) / ((s - u) ^ 2 + d)))
      (slope (a - t ^ 2) ((t - u) ^ 2 + d) t u) t := by
    apply h.congr_deriv
    dsimp [slope]
    field_simp [hA, hB]
  exact (h'.ofReal_comp.const_mul c).cexp

private theorem slope_hasDeriv (a u d t : ℝ) (hA : a - t ^ 2 ≠ 0) (hB : (t - u) ^ 2 + d ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ slope (a - s ^ 2) ((s - u) ^ 2 + d) s u)
      (curvature (a - t ^ 2) ((t - u) ^ 2 + d) t u) t := by
  have h := (((hasDerivAt_id t).const_mul (-2)).fun_div (num_hasDeriv a t) hA).sub
    ((((hasDerivAt_id t).sub_const u).const_mul 2).fun_div (den_hasDeriv u d t) hB)
  apply h.congr_deriv
  dsimp [curvature]
  field_simp [hA, hB]; ring

private theorem second_lineWave (c : ℂ) (a u d t : ℝ) (hA : a - t ^ 2 ≠ 0)
    (hB : (t - u) ^ 2 + d ≠ 0) :
    deriv (deriv (lineWave c a u d)) t = lineWave c a u d t *
      (c ^ 2 * ((slope (a - t ^ 2) ((t - u) ^ 2 + d) t u : ℝ) : ℂ) ^ 2 +
        c * curvature (a - t ^ 2) ((t - u) ^ 2 + d) t u) := by
  have he : deriv (lineWave c a u d) =ᶠ[𝓝 t] fun s ↦
      lineWave c a u d s * (c * slope (a - s ^ 2) ((s - u) ^ 2 + d) s u) := by
    filter_upwards [(num_hasDeriv a t).continuousAt.eventually_ne hA,
      (den_hasDeriv u d t).continuousAt.eventually_ne hB] with s hs hs'
    exact (lineWave_hasDeriv c a u d s hs hs').deriv
  rw [he.deriv_eq]
  have h := (lineWave_hasDeriv c a u d t hA hB).mul
    ((slope_hasDeriv a u d t hA hB).ofReal_comp.const_mul c)
  exact h.congr_deriv (by ring) |>.deriv

private theorem polar_identities (x y u v A B : ℝ) (ha : A = 1 - x ^ 2 - y ^ 2)
    (hb : B = (x - u) ^ 2 + (y - v) ^ 2) (huv : u ^ 2 + v ^ 2 = 1) (hA : A ≠ 0) (hB : B ≠ 0) :
    slope A B x u ^ 2 + slope A B y v ^ 2 = 4 / A ^ 2 ∧
      curvature A B x u + curvature A B y v = -4 / A ^ 2 := by
  have hr : x ^ 2 + y ^ 2 = 1 - A := by linarith
  have hd : 2 * (x * (x - u) + y * (y - v)) = B - A := by nlinarith
  constructor
  · calc
      _ = 4 * ((x ^ 2 + y ^ 2) / A ^ 2 + (2 * (x * (x - u) + y * (y - v))) / (A * B) +
          ((x - u) ^ 2 + (y - v) ^ 2) / B ^ 2) := by unfold slope; ring
      _ = _ := by rw [hr, hd, ← hb]; field_simp [hA, hB]; ring
  · calc
      _ = -4 / A - 4 * (x ^ 2 + y ^ 2) / A ^ 2 - 4 / B +
          4 * ((x - u) ^ 2 + (y - v) ^ 2) / B ^ 2 := by unfold curvature; ring
      _ = _ := by rw [hr, ← hb]; field_simp [hA, hB]; ring

private theorem kernel_xy (b : Circle) (x y : ℝ) :
    poissonKernel 0 (⟨x, y⟩ : ℂ) b =
      (1 - x ^ 2 - y ^ 2) / ((x - (b : ℂ).re) ^ 2 + (y - (b : ℂ).im) ^ 2) := by
  simp only [poissonKernel_def, sub_zero, Circle.norm_coe, one_pow, ← normSq_eq_norm_sq,
    normSq_apply, sub_re, sub_im]
  ring

/-- At every open disc point `z`, each horocyclic wave of complex spectral parameter `ρ` and
unit boundary point `b` satisfies `Δe = −(ρ²+1/4)e`, for the Cartesian disc Laplacian of
curvature `−1`. This is a pointwise differential equation, not an `L²` eigenvector claim.
Sources: P. Chossat (2020), §5.1, Proposition 3 and Eq. (23),
doi:10.1186/s13408-020-0079-y. -/
theorem discLaplacian_horocyclicWave (ρ : ℂ) (b : Circle) (z : UnitDisc) :
    discLaplacian (horocyclicWave ρ b) z = -(ρ ^ 2 + 1 / 4) * horocyclicWave ρ b z := by
  let x := z.re
  let y := z.im
  let u := (b : ℂ).re
  let v := (b : ℂ).im
  let A := 1 - x ^ 2 - y ^ 2
  let B := (x - u) ^ 2 + (y - v) ^ 2
  let c := I * ρ + 1 / 2
  have hb : u ^ 2 + v ^ 2 = 1 := by
    simpa [u, v, sq, normSq_apply] using Circle.normSq_coe b
  have hz : x ^ 2 + y ^ 2 < 1 := by
    simpa only [x, y, re, im, sq, normSq_apply] using z.normSq_lt_one
  have hA : A ≠ 0 := by dsimp [A]; linarith
  have hB : B ≠ 0 := by
    intro h
    have hzero : (x - u) ^ 2 + (y - v) ^ 2 = 0 := h
    have hx : x = u := sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      linarith [sq_nonneg (x - u), sq_nonneg (y - v)]
    have hy : y = v := sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      linarith [sq_nonneg (x - u), sq_nonneg (y - v)]
    rw [hx, hy, hb] at hz
    exact hz.false
  have hhor (t : ℝ) : horocyclicWave ρ b ⟨t, y⟩ = lineWave c (1 - y ^ 2) u ((y - v) ^ 2) t := by
    simp only [horocyclicWave, kernel_xy, lineWave, c, u, v]
    rw [show 1 - t ^ 2 - y ^ 2 = 1 - y ^ 2 - t ^ 2 by ring]
  have hver (t : ℝ) : horocyclicWave ρ b ⟨x, t⟩ = lineWave c (1 - x ^ 2) v ((x - u) ^ 2) t := by
    simp only [horocyclicWave, kernel_xy, lineWave, c, u, v]
    rw [add_comm ((x - (b : ℂ).re) ^ 2)]
  have ha' : 1 - y ^ 2 - x ^ 2 = A := by dsimp [A]; ring
  have hb' : (y - v) ^ 2 + (x - u) ^ 2 = B := add_comm _ _
  have dh := second_lineWave c (1 - y ^ 2) u ((y - v) ^ 2) x (ha' ▸ hA) hB
  have dv := second_lineWave c (1 - x ^ 2) v ((x - u) ^ 2) y hA (hb' ▸ hB)
  rw [← hhor x, ha'] at dh
  rw [← hver y, hb'] at dv
  obtain ⟨hg, hl⟩ := polar_identities x y u v A B rfl rfl hb hA hB
  have hg' : (slope A B x u : ℂ) ^ 2 + (slope A B y v : ℂ) ^ 2 = 4 / (A : ℂ) ^ 2 := by
    exact_mod_cast hg
  have hl' : (curvature A B x u : ℂ) + (curvature A B y v : ℂ) = -4 / (A : ℂ) ^ 2 := by
    exact_mod_cast hl
  change ((A ^ 2 / 4 : ℝ) : ℂ) * (deriv (deriv (fun t : ℝ ↦ horocyclicWave ρ b ⟨t, y⟩)) x +
      deriv (deriv (fun t : ℝ ↦ horocyclicWave ρ b ⟨x, t⟩)) y) = _
  rw [funext hhor, funext hver, dh, dv]
  push_cast
  let w := horocyclicWave ρ b (⟨x, y⟩ : ℂ)
  change _ = -(ρ ^ 2 + 1 / 4) * w
  calc
    _ = (A : ℂ) ^ 2 / 4 * w * (c ^ 2 * ((slope A B x u : ℂ) ^ 2 + (slope A B y v : ℂ) ^ 2) +
        c * ((curvature A B x u : ℂ) + curvature A B y v)) := by dsimp only [w]; ring
    _ = (c ^ 2 - c) * w := by
      rw [hg', hl']
      have hAc : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr hA
      field_simp [hAc]
      ring
    _ = _ := by
      have hc : c ^ 2 - c = -(ρ ^ 2 + 1 / 4) := by
        dsimp only [c]
        linear_combination ρ ^ 2 * Complex.I_sq
      rw [hc]

end Complex.UnitDisc
