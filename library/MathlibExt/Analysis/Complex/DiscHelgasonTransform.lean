/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.HelgasonRadialConvolution
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-!
# The Helgason–Fourier transform on the open disc

We integrate with the same hyperbolic area for all boundary directions: it is the image of
`dx dy/y²` in the chart at `1`. Changing the boundary chart amounts to an area-preserving
real Möbius transformation. The resulting multiplier theorem concerns functions on the disc,
not a separate field for each boundary point.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Matrix
open scoped ComplexConjugate MatrixGroups UpperHalfPlane

namespace Complex.UnitDisc

private theorem normRow (s : Circle) : (s : ℂ).re ^ 2 + (s : ℂ).im ^ 2 = 1 := by
  simpa only [sq, normSq_apply] using Circle.normSq_coe s

private def rotateHalfPlane (s : Circle) : GL (Fin 2) ℝ :=
  .mkOfDetNeZero !![(s : ℂ).re, (s : ℂ).im; -(s : ℂ).im, (s : ℂ).re] (by
    simp [Matrix.det_fin_two, ← sq, normRow])

private theorem rotate_chart (s : Circle) (z : ℍ) :
    boundaryChart 1 (rotateHalfPlane s • z) = boundaryChart (s * s) z := by
  let Z : ℂ := z
  let w : ℂ := ((rotateHalfPlane s • z : ℍ) : ℂ)
  let N : ℂ := (s : ℂ).re * Z + (s : ℂ).im
  let D : ℂ := -((s : ℂ).im : ℂ) * Z + (s : ℂ).re
  have hD : D ≠ 0 := by
    simpa [D, Z, UpperHalfPlane.denom, rotateHalfPlane] using
      UpperHalfPlane.denom_ne_zero (rotateHalfPlane s) z
  have hdet : 0 < (rotateHalfPlane s).det.val := by
    simp [rotateHalfPlane, Matrix.det_fin_two, ← sq, normRow]
  have hw : w * D = N := by
    apply (eq_div_iff hD).mp
    simpa [w, N, D, Z, UpperHalfPlane.num, UpperHalfPlane.denom, rotateHalfPlane] using
      UpperHalfPlane.coe_smul_of_det_pos hdet z
  have hn : N - I * D = (s : ℂ) * (Z - I) := by
    apply Complex.ext <;> simp [N, D, mul_re, mul_im] <;> ring
  have hd : N + I * D = conj (s : ℂ) * (Z + I) := by
    apply Complex.ext <;> simp [N, D, mul_re, mul_im] <;> ring
  have hn' : (w - I) * D = (s : ℂ) * (Z - I) := by rw [sub_mul, hw, hn]
  have hd' : (w + I) * D = conj (s : ℂ) * (Z + I) := by rw [add_mul, hw, hd]
  have hb (t : ℍ) : (t : ℂ) + I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [add_im, I_im, zero_im, UpperHalfPlane.coe_im] at hi
    linarith [t.im_pos]
  have hs : (s : ℂ) * conj (s : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, mul_inv_cancel₀ s.coe_ne_zero]
  let q := (Z - I) / (Z + I)
  have hq : q * (Z + I) = Z - I := div_mul_cancel₀ _ (hb z)
  apply coe_injective
  simp only [boundaryChart, coe_mk, Circle.coe_one, one_mul, Circle.coe_mul]
  apply (div_eq_iff (hb (rotateHalfPlane s • z))).2
  apply mul_right_cancel₀ hD
  change (w - I) * D = ((s : ℂ) * s * q * (w + I)) * D
  calc
    _ = (s : ℂ) * (Z - I) := hn'
    _ = (s : ℂ) * s * q * (conj (s : ℂ) * (Z + I)) := by
      calc
        _ = (s : ℂ) * (s * conj (s : ℂ)) * (q * (Z + I)) := by rw [hs, hq, mul_one]
        _ = _ := by ring
    _ = _ := by rw [← hd']; ring

/-- The hyperbolic area integral of a complex function `f` on the disc is the integral of
`f((u−i)/(u+i))` over the upper half-plane with its invariant area `dx dy/y²`. This fixes the
normalization independent of any boundary parameter and uses totalized Bochner integration.
Sources: P. Chossat (2020), §§4–5, doi:10.1186/s13408-020-0079-y. The curvature `−1` metric
before Proposition 1 gives the disc area `4 dx dy / (1−|z|²)²`. The surface element printed
after Eq. (16) instead has exponent `−1` on `1−|z|²`. This definition uses the metric-derived
normalization via the upper half-plane chart, not that printed exponent. -/
def discAreaIntegral (f : UnitDisc → ℂ) : ℂ := ∫ u : ℍ, f (boundaryChart 1 u)

/-- For any unit boundary point `b` and disc function `f`, the same hyperbolic area integral
is obtained using the chart `b(u−i)/(u+i)` with half-plane area `dx dy/y²`.
Sources: derived here from Möbius invariance of hyperbolic area; P. Chossat (2020), §§4–5,
doi:10.1186/s13408-020-0079-y. -/
theorem discAreaIntegral_eq_chart (b : Circle) (f : UnitDisc → ℂ) :
    discAreaIntegral f = ∫ u : ℍ, f (boundaryChart b u) := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective b
  let s := Circle.exp (t / 2)
  have hs : s * s = b := by
    change Circle.exp (t / 2) * Circle.exp (t / 2) = _
    rw [← Circle.exp_add, show t / 2 + t / 2 = t by ring, ht]
  unfold discAreaIntegral
  rw [← integral_smul_eq_self (g := rotateHalfPlane s) (fun u : ℍ ↦ f (boundaryChart 1 u))]
  simp only [rotate_chart, hs]

/-- For a function `f` on the open disc, a complex frequency `ρ`, and unit boundary point
`b`, its Helgason–Fourier coefficient is `∫ f(z)e(−ρ,b,z) dm(z)` for hyperbolic area `dm`,
with zero the totalized value if the integrand is not integrable.
Sources: P. Chossat (2020), Definition 3 and Eq. (24), doi:10.1186/s13408-020-0079-y. -/
def helgasonTransform (f : UnitDisc → ℂ) (ρ : ℂ) (b : Circle) : ℂ :=
  discAreaIntegral (fun z ↦ f z * horocyclicWave (-ρ) b z)

/-- The radial integral operator of a complex distance profile `k` acting on a disc function
`f` is `x ↦ ∫ k(d(x,y)) f(y) dm(y)`, with hyperbolic distance and area, totalized as usual.
Sources: P. Chossat (2020), Eq. (22) and Definition 2, doi:10.1186/s13408-020-0079-y. -/
def radialConvolution (k : ℝ → ℂ) (f : UnitDisc → ℂ) (x : UnitDisc) : ℂ :=
  discAreaIntegral (fun y ↦ k (poincareDistance x y) * f y)

private theorem transform_chart (f : UnitDisc → ℂ) (ρ : ℂ) (b : Circle) :
    helgasonTransform f ρ b = helgasonCoefficient ρ b (fun u ↦ f (boundaryChart b u)) :=
  discAreaIntegral_eq_chart b _

private theorem radial_chart (k : ℝ → ℂ) (f : UnitDisc → ℂ) (b : Circle) (z : ℍ) :
    radialConvolution k f (boundaryChart b z) = ∫ u : ℍ, k (dist z u) * f (boundaryChart b u) := by
  rw [radialConvolution, discAreaIntegral_eq_chart b]
  simp only [poincareDistance_boundaryChart]

private theorem chart_I (b : Circle) : boundaryChart b UpperHalfPlane.I = 0 := by
  apply coe_injective
  simp [boundaryChart]

/-- For a radial origin profile at any complex frequency `ρ`, its Helgason transform is
independent of the unit boundary direction `b`. Its common value is the half-plane integral
of `k(d(i,u)) exp((−iρ+1/2) log(Im u))`, with the totalized Bochner convention.
Sources: derived from P. Chossat (2020), Eqs. (23)–(24) and Proposition 4,
doi:10.1186/s13408-020-0079-y. -/
theorem helgasonTransform_originProfile (k : ℝ → ℂ) (ρ : ℂ) (b : Circle) :
    helgasonTransform (fun y ↦ k (poincareDistance 0 y)) ρ b =
      ∫ u : ℍ, k (dist UpperHalfPlane.I u) * exp ((I * (-ρ) + 1 / 2) * Real.log u.im) := by
  rw [transform_chart, helgasonCoefficient]
  have ho (u : ℍ) : poincareDistance 0 (boundaryChart b u) = dist UpperHalfPlane.I u := by
    rw [← chart_I b, poincareDistance_boundaryChart]
  simp only [ho, horocyclicWave_boundaryChart]

/-- For a complex profile `k`, disc function `f`, complex frequency `ρ`, and unit boundary
point `b`, the Helgason–Fourier transform of the radial convolution is the product of the
transform of `f` and the transform of `y ↦ k(d(0,y))`. Assume absolute integrability of the
weighted double integrand `k(d(x,y)) f(y) e(−ρ,b,x)` for product hyperbolic area, expressed
in the chart at `b`. This asserts a pointwise multiplier at parameters where Fubini applies.
Sources: P. Chossat (2020), Definition 3, Eq. (24), and Proposition 4,
doi:10.1186/s13408-020-0079-y; the pointwise absolute convergence hypothesis is explicit. -/
theorem helgasonTransform_radialConvolution (k : ℝ → ℂ) (f : UnitDisc → ℂ) (ρ : ℂ) (b : Circle)
    (h : Integrable (fun p : ℍ × ℍ ↦ k (dist p.1 p.2) * f (boundaryChart b p.2) *
      horocyclicWave (-ρ) b (boundaryChart b p.1)) (volume.prod volume)) :
    helgasonTransform (radialConvolution k f) ρ b =
      helgasonTransform f ρ b * helgasonTransform (fun y ↦ k (poincareDistance 0 y)) ρ b := by
  have ho (u : ℍ) : poincareDistance 0 (boundaryChart b u) = dist UpperHalfPlane.I u := by
    rw [← chart_I b, poincareDistance_boundaryChart]
  simp only [transform_chart, radial_chart, ho]
  exact helgasonCoefficient_radialIntegral k _ ρ b h

/-- For any complex radial profile `k`, boundary direction `b`, complex parameter `ρ` and
open disc point `x`, convolution with the plane wave at `ρ` gives that wave times the
Helgason transform of the origin profile at `−ρ`. The same totalized integrals occur on
both sides, without needing pointwise assumptions on `k`.
Sources: derived from P. Chossat (2020), Eqs. (22)–(24), doi:10.1186/s13408-020-0079-y. -/
theorem radialConvolution_horocyclicWave (k : ℝ → ℂ) (ρ : ℂ) (b : Circle) (x : UnitDisc) :
    radialConvolution k (fun y ↦ horocyclicWave ρ b y) x = horocyclicWave ρ b x *
      helgasonTransform (fun y ↦ k (poincareDistance 0 y)) (-ρ) b := by
  obtain ⟨p, rfl⟩ := boundaryChart_surjective b x
  have ho (u : ℍ) : poincareDistance 0 (boundaryChart b u) = dist UpperHalfPlane.I u := by
    rw [← chart_I b, poincareDistance_boundaryChart]
  rw [radial_chart, radialIntegral_horocyclicWave, transform_chart]
  simp only [helgasonCoefficient, ho, neg_neg]

end Complex.UnitDisc
