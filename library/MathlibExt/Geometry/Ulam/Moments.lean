/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Ulam.Slices
import MathlibExt.Analysis.Integration.LeibnizRectangle
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-!
# Change in the moments of the submerged part

For `n > 0` the oriented interval from zero to the cutting line describes the change from
the horizontal cut. Its endpoint can pass outside the solid: the density is already zero
there. Differentiation gives a linear combination of the two section moments.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.UlamWanted.Ulam.Meridian

open MeasureTheory Set Filter Topology
open scoped Real ContDiff

variable {n : ℕ} (m : Meridian n)

/-- The height of the cutting line of slope `s` at axial coordinate `x`. -/
def line (s x : ℝ) : ℝ := s * x + intercept m.e s

/-- The `n`th power of the section radius at `(x,y)` with axial coordinate projected
onto the closed interval of the body. -/
def density (x y : ℝ) : ℝ := √(m.F (projIcc (-m.L) m.R m.ordered.le x) - y ^ 2) ^ n

/-- On the axial interval the density uses the squared meridian height, by
`Set.projIcc_of_mem`. -/
theorem density_eq {x : ℝ} (hx : x ∈ m.axis) (y : ℝ) :
    m.density x y = √(m.F x - y ^ 2) ^ n := by
  rw [density, projIcc_of_mem m.ordered.le hx]

/-- The section density is continuous on the whole coordinate plane. -/
theorem continuous_density : Continuous m.density.uncurry := by
  have h : Continuous (fun x : ℝ => m.F (projIcc (-m.L) m.R m.ordered.le x)) :=
    m.continuousOn.domRestrict.comp continuous_projIcc
  exact ((h.comp continuous_fst).sub (continuous_snd.pow 2)).sqrt.pow n

/-- The intercept is smooth on the entire real slope axis. -/
theorem smooth_intercept : ContDiff ℝ ∞ (intercept m.e) := by
  have h : ContDiff ℝ ∞ cutParam := by
    unfold cutParam
    fun_prop (disch := intro s; positivity)
  exact contDiff_const.mul (interceptBump.contDiff.comp h)

/-- Oriented integral of the affine function with coefficients `p`, `q`, `c` against
the section density from height zero to the cutting line. For `n > 0` this gives the change
in the cap moment without the transverse unit-ball volume factor. -/
def change (p q c s : ℝ) : ℝ :=
  ∫ x in -m.L..m.R, ∫ y in (0 : ℝ)..m.line s x, (p * x + q * y + c) * m.density x y

private lemma change_deriv (p q c s : ℝ) :
    HasDerivAt (m.change p q c)
      (∫ x in -m.L..m.R, (p * x + q * m.line s x + c) * m.density x (m.line s x) *
        (x + deriv (intercept m.e) s)) s := by
  let f (x y : ℝ) := (p * x + q * y + c) * m.density x y
  have hf : Continuous f.uncurry := by
    have h := m.continuous_density
    exact (by fun_prop : Continuous (fun z : ℝ × ℝ => p * z.1 + q * z.2 + c)).mul h
  let A (x t : ℝ) := ∫ y in (0 : ℝ)..m.line t x, f x y
  let B (x t : ℝ) := f x (m.line t x) * (x + deriv (intercept m.e) t)
  have hl : Continuous (fun z : ℝ × ℝ => m.line z.2 z.1) := by
    have h := m.smooth_intercept.continuous
    unfold line
    fun_prop
  have hA : Continuous A.uncurry :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun z : ℝ × ℝ => f z.1) (hf.comp (continuous_fst.fst.prodMk continuous_snd)) hl
  have hB : Continuous B.uncurry := (hf.comp (continuous_fst.prodMk hl)).mul
    (continuous_fst.add ((m.smooth_intercept.continuous_deriv (by simp)).comp continuous_snd))
  have hD (x t : ℝ) : HasDerivAt (A x) (B x t) t := by
    have hc := hf.uncurry_left x
    have hline : HasDerivAt (fun r => m.line r x) (x + deriv (intercept m.e) t) t := by
      simpa only [line, one_mul] using! ((hasDerivAt_id' t).mul_const x).add
        ((m.smooth_intercept.differentiable (by simp) t).hasDerivAt)
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (m.line t x))
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).comp t hline
  have hm := Icc_mem_nhds (show s - 1 < s by linarith) (show s < s + 1 by linarith)
  exact (intervalIntegral.hasDerivWithinAt_integral_on_rectangle (f := A) (p := B) m.ordered.le
    hA.continuousOn hB.continuousOn (fun x _ t _ => (hD x t).hasDerivWithinAt)
    (mem_of_mem_nhds hm)).hasDerivAt hm

private lemma change_deriv_eq (hn : 0 < n) (p q c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (m.change p q c)
      ((p + q * s) * (momentConstant n / √(1 + s ^ 2) ^ 3)) s := by
  let H := deriv (intercept m.e) s
  let T (x : ℝ) := sectionPair n (x + H) (m.F x - (s * x + intercept m.e s) ^ 2)
  let A := q * intercept m.e s + c - (p + q * s) * H
  let B := p + q * s
  let L := A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hc : ContinuousOn T (uIcc (-m.L) m.R) := by
    rw [uIcc_of_le m.ordered.le]
    have hf : ContinuousOn m.F (Icc (-m.L) m.R) := m.continuousOn
    unfold T sectionPair
    fun_prop
  have ht : (∫ x in -m.L..m.R, T x) = (0, momentConstant n / √(1 + s ^ 2) ^ 3) :=
    m.section_moments hn hs
  have he : (∫ x in -m.L..m.R, L (T x)) = (p + q * s) * (momentConstant n / √(1 + s ^ 2) ^ 3) := by
    rw [L.intervalIntegral_comp_comm hc.intervalIntegrable, ht]
    simp [L, B]
  rw [← he]
  convert m.change_deriv p q c s using 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le m.ordered.le] at hx
  change A * (T x).1 + B * (T x).2 =
    (p * x + q * m.line s x + c) * m.density x (m.line s x) * (x + H)
  rw [m.density_eq hx]
  simp only [T, A, B, sectionPair, line]
  ring

private lemma primitive_deriv (p q C s : ℝ) :
    HasDerivAt (fun t : ℝ => (p * t - q) * C / √(1 + t ^ 2) + q * C)
      ((p + q * s) * (C / √(1 + s ^ 2) ^ 3)) s := by
  have h1 : HasDerivAt (fun t => (p * t - q) * C) (p * C) s := by
    simpa using (((hasDerivAt_id' s).const_mul p).sub_const q).mul_const C
  have h2 : HasDerivAt (fun t => 1 + t ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_id' s).pow 2).const_add 1
  have hp : 0 < 1 + s ^ 2 := by positivity
  have h3 := h2.sqrt hp.ne'
  have h4 := (h1.div h3 (Real.sqrt_pos_of_pos hp).ne').add_const (q * C)
  convert h4 using 1
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

/-- For `n > 0` and `s ≥ 0` the change of the affine moment with coefficients `p,q,c`
is `((p*s - q) / √(1 + s²) + q)` times `momentConstant n`. In particular the constant
term makes no contribution. -/
theorem change_eq (hn : 0 < n) (p q c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    m.change p q c s = (p * s - q) * momentConstant n / √(1 + s ^ 2) + q * momentConstant n := by
  let g (t : ℝ) := (p * t - q) * momentConstant n / √(1 + t ^ 2) + q * momentConstant n
  have h {t : ℝ} (ht : 0 ≤ t) := m.change_deriv_eq hn p q c ht
  have h0 : m.change p q c 0 = g 0 := by
    simp [change, line, (intercept_values m.e).1, g]
  refine eq_of_has_deriv_right_eq (f := m.change p q c) (g := g)
    (f' := fun t => (p + q * t) * (momentConstant n / √(1 + t ^ 2) ^ 3))
    (fun t ht => (h ht.1).hasDerivWithinAt)
    (fun t _ => (primitive_deriv p q _ t).hasDerivWithinAt)
    (fun t ht => (m.change_deriv p q c t).continuousAt.continuousWithinAt)
    (fun t _ => (primitive_deriv p q _ t).continuousAt.continuousWithinAt)
    h0 s ⟨hs, le_rfl⟩

end MathlibExt.Geometry.UlamWanted.Ulam.Meridian
