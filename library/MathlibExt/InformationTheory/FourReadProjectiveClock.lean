/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Global affine clock units from local projective shapes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §4.2, Theorem 4.17, p. 93. Vadhan studies walks producing
ordered observations. The identifiability result for overlapping projective clock readings is
local.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.FourReadProjectiveClock
open Filter
open scoped Topology

/-- **Shape reading of four increasing ticks.**
For a strictly increasing clock trace, the cross ratio compares the displacement of
the fourth tick from the first and second against the respective displacements of the
third. The reading uses four neighboring samples; a new choice of projective coordinate
at each read need not preserve ordinary differences or lengths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §4.2, Theorem 4.17, p. 93. Vadhan uses sequences of ordered
samples. The local cross-ratio clock readout is defined here. -/
noncomputable def shape (x : ℕ → ℝ) (i : ℕ) :=
  (x (i+3)-x i)*(x (i+2)-x (i+1))/((x (i+3)-x (i+1))*(x (i+2)-x i))

private theorem extend (x y : ℕ → ℝ) (ix : StrictMono x) (iy : StrictMono y) (o : ℕ)
    (same : shape x o = shape y o) (a b d e : ℝ) (nz : a * e - b * d ≠ 0)
    (known : ∀ j ≤ 2, y (o + j) * (d * x (o + j) + e) = a * x (o + j) + b) :
    y (o+3)*(d*x (o+3)+e)=a*x (o+3)+b := by
  let X := fun j ↦ x (o+j); let Y := fun j ↦ y (o+j)
  let D := fun j ↦ d*X j+e; let N := fun j ↦ a*X j+b; let det := a*e-b*d
  have rel (j) (hj : j≤2) : Y j*D j=N j := known j hj
  have den (j) (hj : j≤2) : D j≠0 := by
    intro z; have h := rel j hj; rw [z,mul_zero] at h; apply nz
    dsimp [D] at z; dsimp [N] at h; linear_combination a*z+d*h
  have tie (i j) (hi : i≤2) (hj : j≤2) : det*(X j-X i)=(Y j-Y i)*D j*D i := by
    have h := rel i hi; have k := rel j hj
    dsimp [det,D,N] at *; linear_combination (d*X j+e)*h-(d*X i+e)*k
  have endtie (i) (hi : i≤2) : det*(X 3-X i)=(N 3-D 3*Y i)*D i := by
    have h := rel i hi; dsimp [det,D,N] at *; linear_combination (d*X 3+e)*h
  have dx (i j : ℕ) (lt : i<j) : 0<X j-X i := sub_pos.mpr (ix (by omega))
  have dy (i j : ℕ) (lt : i<j) : 0<Y j-Y i := sub_pos.mpr (iy (by omega))
  change ((X 3-X 0)*(X 2-X 1))/((X 3-X 1)*(X 2-X 0)) =
    ((Y 3-Y 0)*(Y 2-Y 1))/((Y 3-Y 1)*(Y 2-Y 0)) at same
  have e0 := (div_eq_div_iff (mul_pos (dx 1 3 (by decide)) (dx 0 2 (by decide))).ne'
    (mul_pos (dy 1 3 (by decide)) (dy 0 2 (by decide))).ne').mp same
  have eq : (det*(X 3-X 0))*(det*(X 2-X 1))*(Y 3-Y 1)*(Y 2-Y 0) =
      (det*(X 3-X 1))*(det*(X 2-X 0))*(Y 3-Y 0)*(Y 2-Y 1) := by linear_combination det^2*e0
  rw [endtie 0 (by decide),endtie 1 (by decide),tie 1 2 (by decide) (by decide),
    tie 0 2 (by decide) (by decide)] at eq
  let coeff := D 0*D 1*D 2*(Y 2-Y 1)*(Y 2-Y 0)*(Y 1-Y 0)
  have c : coeff≠0 := by
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (den 0 (by decide))
      (den 1 (by decide))) (den 2 (by decide))) (dy 1 2 (by decide)).ne') (dy 0 2 (by decide)).ne')
      (dy 0 1 (by decide)).ne'
  change Y 3*D 3=N 3; apply mul_left_cancel₀ c; dsimp [coeff]; linear_combination eq

/-- **Local projective clock readings identify an unbounded increasing trace up to affine units.**
Let two positive clock traces be strictly increasing and tend to infinity. If the shape
readings agree for every four consecutive ticks, a single positive multiplier and a
single additive offset relate the traces at every tick. No growth rate, equal spacing,
or polynomial clock model is assumed. The unboundedness is essential: a bounded
increasing fractional-linear remapping can preserve all four-tick readings without
being affine, for example the traces $n + 1$ and $1 - 1/(n + 2)$ (checked in the tests).
The proof uses positivity of ticks only to form reciprocal readings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §4.2, Theorem 4.17, p. 93. Vadhan studies ordered observations
along walks. Global affine identification from overlapping projective clock readings is proved
here. -/
theorem identify (x y : ℕ → ℝ) (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i)
    (ix : StrictMono x) (iy : StrictMono y) (gx : Tendsto x atTop atTop) (gy : Tendsto y atTop
        atTop)
    (same : ∀ i, shape x i = shape y i) : ∃ a > 0, ∃ b, ∀ i, y i = a * x i + b := by
  let u := (x 2-x 0)*(y 2-y 1); let v := (x 2-x 1)*(y 2-y 0)
  let a := y 0*u-y 1*v; let b := -(y 0*u*x 1)+y 1*v*x 0
  let d := u-v; let e := -(u*x 1)+v*x 0
  have init (j : ℕ) (h : j≤2) : y j*(d*x j+e)=a*x j+b := by
    interval_cases j <;> dsimp [a,b,d,e,u,v] <;> ring
  have det : a*e-b*d≠0 := by
    have id : a*e-b*d=u*v*(y 1-y 0)*(x 1-x 0) := by dsimp [a,b,d,e]; ring
    rw [id]; dsimp [u,v]; apply ne_of_gt; apply_rules [mul_pos,sub_pos.mpr,ix,iy] <;> decide
  have eq (k : ℕ) : y k*(d*x k+e)=a*x k+b := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases small : k≤2
      · exact init k small
      · let o := k-3; have h : o+3=k := by dsimp [o]; omega
        rw [←h]; exact extend x y ix iy o (same o) a b d e det (fun j hj ↦ ih (o+j) (by omega))
  have rx := tendsto_inv_atTop_zero.comp gx; have ry := tendsto_inv_atTop_zero.comp gy
  have zero : d=0 := by
    have limit : Tendsto (fun i ↦ a*(y i)⁻¹+b*(x i)⁻¹*(y i)⁻¹-e*(x i)⁻¹) atTop (𝓝 0) := by
      convert ((ry.const_mul a).add (((rx.const_mul b).mul ry))).sub (rx.const_mul e) using 1
          <;> first | rfl | norm_num
    have law (i) : a*(y i)⁻¹+b*(x i)⁻¹*(y i)⁻¹-e*(x i)⁻¹=d := by
      field_simp [(px i).ne',(py i).ne']; linear_combination -(eq i)
    simp only [law] at limit; exact tendsto_nhds_unique tendsto_const_nhds limit
  have en : e≠0 := by intro z; simp [z,zero] at det
  have affine (i) : y i=(a/e)*x i+b/e := by
    have z := eq i; rw [zero,zero_mul,zero_add] at z; field_simp [en]; linear_combination z
  have h := iy (by decide : (0:ℕ)<1); rw [affine 0,affine 1] at h
  refine ⟨a/e,?_,b/e,affine⟩
  by_contra! bad; have z := mul_le_mul_of_nonpos_left (ix (by decide : (0:ℕ)<1)).le bad; linarith

end MathlibExt.InformationTheory.FourReadProjectiveClock
