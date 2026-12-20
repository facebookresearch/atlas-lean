/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Local survey observations in an east–north–up frame

The east–north–up offset `surveyObservationOffset s z α` of a survey observation with slope
distance $s$, zenith angle $z$ from up and azimuth $\alpha$ clockwise from north, and its
properties in a right-handed orthonormal east–north–up frame (`surveyObservation_enu`).

## Implementation notes

The declarations keep the full names under which they were stated in the wanted module, so their
pages stay linked. The target offset is the frame's coordinate map applied to the coordinate
vector, so its norm is the slope distance and its inner product with the up vector is
$s \cos z$. The angle from up is $\arccos(\cos z) = z$, and the horizontal part is $s \sin z$
times the unit vector $\cos\alpha \cdot \mathrm{north} + \sin\alpha \cdot \mathrm{east}$. Two
azimuths in $[0, 2\pi)$ with the same cosine and sine differ by a multiple of $2\pi$, hence
agree. For the orientation, the matrix whose columns are the frame vectors is
orthogonal, so its determinant is $\pm 1$, and with positive determinant its adjugate is its
transpose; the last row of the adjugate is the cross product of the first two columns, so
$\mathrm{east} \times \mathrm{north} = \mathrm{up}$ (`Matrix.adjugate_fin_three`).
-/

namespace WantedExt.EarthScience

/-- For real inputs $s,z,\alpha$, the east–north–up offset is
$(s\sin z\sin\alpha,\ s\sin z\cos\alpha,\ s\cos z)$. For a survey observation, $s$ is slope
distance, $z$ is measured from up and $\alpha$ clockwise from north, both in radians.

Source: OpenStax, *Calculus Volume 3*, §2.7, Theorem 2.16,
https://openstax.org/books/calculus-volume-3/pages/2-7-cylindrical-and-spherical-coordinates, with
east as x, north as y, and θ = π/2 − α. -/
public noncomputable def surveyObservationOffset (s z α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  -- `!₂[...]` would elaborate the exponent `2 : ℝ≥0∞` here, through `instOfNatAtLeastTwo`, whose
  -- proof argument Lean abstracts into a private auxiliary lemma of this definition; the exponent
  -- is taken from the type `EuclideanSpace ℝ (Fin 3)` instead.
  WithLp.toLp _ ![s * Real.sin z * Real.sin α, s * Real.sin z * Real.cos α, s * Real.cos z]

/-- In a fixed right-handed orthonormal east–north–up frame, an idealized observation with
slope distance `s > 0`, zenith `0 < z < π` from up, and azimuth `0 ≤ α < 2π` clockwise
from north determines the offset `F = (s sin z sin α, s sin z cos α, s cos z)` and target
`P = O + b.repr.symm F`. Its slope norm is `s`, its angle from up is `z`, and its horizontal
part has positive length `s sin z` and direction `A α = cos α • north + sin α • east`.
The azimuth is the unique representative in `[0, 2π)` of this horizontal direction.

The spherical-coordinate equalities substitute `ρ = s`, `φ = z`, `θ = π / 2 - α` into
OpenStax's formulas, with east as `x` and north as `y`. Right-handedness is the positive
column determinant relative to the ambient standard basis. The cross product of north
with east is negative up. `A 0 = north`. For every real `t`, the derivative of `A` at `t` is
`T(t) = cos t • east − sin t • north`, and `A(t) × T(t) = −up`. In particular, `T(0) = east`:
increasing azimuth turns clockwise when viewed from positive up towards the origin.

Up is the chosen local vertical and north the declared horizontal reference. All lengths
use one common unit. Trigonometric arguments are radians; multiply degree readings by `π / 180`.
The horizontal distance here is local Euclidean distance and is not automatically a map-grid
or ellipsoidal distance; field interpretation also requires reference-surface and datum context.

Sources: Penn State GEOG 160, §5.5, §§5.5.1–5.5.3,
https://courses.ems.psu.edu/geog160/node/1926;
University of Texas at Tyler, CENG 2336 Geomatics, Fall 2026 syllabus, outcomes 2–3 and the
distance/angle lecture topics;
OpenStax, *Calculus Volume 3*, §2.7, Theorem 2.16, "Converting among Spherical, Cylindrical,
and Rectangular Coordinates",
https://openstax.org/books/calculus-volume-3/pages/2-7-cylindrical-and-spherical-coordinates.
OpenStax gives the spherical-to-rectangular formulas. Clockwise from the declared north is the
azimuth convention used here. Penn State supplies surveying context; the UT Tyler syllabus is cited
for the course outcomes only. The moving-frame identities are not attributed to these sources. -/
public theorem surveyObservation_enu
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (h_rightHanded : 0 < Matrix.det (fun i j : Fin 3 => b j i))
    (O : EuclideanSpace ℝ (Fin 3)) (s z α : ℝ)
    (hs : 0 < s) (hz : 0 < z ∧ z < Real.pi) (hα : 0 ≤ α ∧ α < 2 * Real.pi) :
    let F := surveyObservationOffset s z α
    let P := O + b.repr.symm F
    let H := P - O - (inner ℝ (P - O) (b 2)) • b 2
    let A : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t => Real.cos t • b 1 + Real.sin t • b 0
    let T : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t => Real.cos t • b 0 - Real.sin t • b 1
    F 0 = s * Real.sin z * Real.cos (Real.pi / 2 - α) ∧
    F 1 = s * Real.sin z * Real.sin (Real.pi / 2 - α) ∧
    P - O = (F 0) • b 0 + (F 1) • b 1 + (F 2) • b 2 ∧
    ‖P - O‖ = s ∧
    InnerProductGeometry.angle (P - O) (b 2) = z ∧
    H = (s * Real.sin z) • A α ∧
    ‖H‖ = s * Real.sin z ∧
    0 < ‖H‖ ∧
    (∀ β : ℝ, 0 ≤ β ∧ β < 2 * Real.pi →
      (H = (s * Real.sin z) • A β ↔ β = α)) ∧
    crossProduct (fun i => b 1 i) (fun i => b 0 i) = (fun i => -(b 2 i)) ∧
    A 0 = b 1 ∧ T 0 = b 0 ∧
    (∀ t : ℝ, HasDerivAt A (T t) t ∧
      crossProduct (fun i => A t i) (fun i => T t i) = (fun i => -(b 2 i))) := by
  intro F P H A T
  have hF0 : F 0 = s * Real.sin z * Real.sin α := by simp [F, surveyObservationOffset]
  have hF1 : F 1 = s * Real.sin z * Real.cos α := by simp [F, surveyObservationOffset]
  have hF2 : F 2 = s * Real.cos z := by simp [F, surveyObservationOffset]
  have hPO : P - O = b.repr.symm F := by simp [P]
  have hsum : b.repr.symm F = (F 0) • b 0 + (F 1) • b 1 + (F 2) • b 2 := by
    rw [← b.sum_repr_symm, Fin.sum_univ_three]
  have hon := orthonormal_iff_ite.1 b.orthonormal
  have hnorm1 : ∀ i, ‖b i‖ = 1 := fun i ↦ b.orthonormal.1 i
  have hinner : ∀ i, inner ℝ (P - O) (b i) = F i := by
    intro i
    rw [hPO, real_inner_comm, ← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have hnormF : ‖F‖ = s := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, sq_abs, hF0, hF1, hF2]
    have : (s * Real.sin z * Real.sin α) ^ 2 + (s * Real.sin z * Real.cos α) ^ 2 +
        (s * Real.cos z) ^ 2 = s ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq α
      have h2 := Real.sin_sq_add_cos_sq z
      linear_combination (s * Real.sin z) ^ 2 * h1 + s ^ 2 * h2
    rw [this, Real.sqrt_sq hs.le]
  have hnormPO : ‖P - O‖ = s := by rw [hPO, LinearIsometryEquiv.norm_map, hnormF]
  have hsinz : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2
  have hH : H = (s * Real.sin z) • A α := by
    change P - O - (inner ℝ (P - O) (b 2)) • b 2 = _
    rw [hinner 2, hPO, hsum, hF0, hF1, hF2]
    simp only [A]
    module
  have hnormA : ∀ β, ‖A β‖ = 1 := by
    intro β
    have hsq : ‖A β‖ ^ 2 = 1 := by
      simp only [A]
      have h10 : inner ℝ (b 1) (b 0) = 0 := by rw [hon 1 0]; simp
      rw [@norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        h10, hnorm1, hnorm1, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [mul_zero, mul_one, add_zero, sq_abs]
      linarith [Real.cos_sq_add_sin_sq β]
    have h0 : 0 ≤ ‖A β‖ := norm_nonneg _
    nlinarith
  have hnormH : ‖H‖ = s * Real.sin z := by
    rw [hH, norm_smul, hnormA, mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos hs hsinz)]
  -- coefficients of `A β` in the basis
  have hA1 : ∀ β, inner ℝ (A β) (b 1) = Real.cos β := by
    intro β
    simp only [A]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hon 1 1, hon 0 1]
    simp
  have hA0 : ∀ β, inner ℝ (A β) (b 0) = Real.sin β := by
    intro β
    simp only [A]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hon 1 0, hon 0 0]
    simp
  -- right-handedness gives the cross product of the first two basis vectors
  have hcross : crossProduct (fun i => b 0 i) (fun i => b 1 i) = (fun i => b 2 i) := by
    set Q : Matrix (Fin 3) (Fin 3) ℝ := fun i j => b j i with hQdef
    have hQQ : Matrix.transpose Q * Q = 1 := by
      ext j k
      rw [Matrix.mul_apply, Matrix.one_apply, ← hon j k]
      simp only [Matrix.transpose_apply]
      simp [Q, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
    have hQQ' : Q * Matrix.transpose Q = 1 := mul_eq_one_comm.1 hQQ
    have hdet : Q.det = 1 := by
      have h1 : (Matrix.transpose Q).det * Q.det = 1 := by
        rw [← Matrix.det_mul, hQQ, Matrix.det_one]
      rw [Matrix.det_transpose] at h1
      have hpos : 0 < Q.det := h_rightHanded
      nlinarith
    have hadj : Q.adjugate = Matrix.transpose Q := by
      calc Q.adjugate = Q.adjugate * (Q * Matrix.transpose Q) := by rw [hQQ', Matrix.mul_one]
        _ = (Q.adjugate * Q) * Matrix.transpose Q := by rw [Matrix.mul_assoc]
        _ = Matrix.transpose Q := by rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]
    funext i
    have h : Q.adjugate 2 i = Q i 2 := by rw [hadj, Matrix.transpose_apply]
    rw [Matrix.adjugate_fin_three] at h
    fin_cases i <;> simp [cross_apply, Q] at h ⊢ <;> linarith
  have hcross' : crossProduct (fun i => b 1 i) (fun i => b 0 i) = (fun i => -(b 2 i)) := by
    rw [← cross_anticomm, hcross]
    rfl
  refine ⟨by rw [hF0, Real.cos_pi_div_two_sub], by rw [hF1, Real.sin_pi_div_two_sub],
    by rw [hPO, hsum], hnormPO, ?_, hH, hnormH, by rw [hnormH]; exact mul_pos hs hsinz, ?_,
    hcross', by simp [A], by simp [T], ?_⟩
  · -- the angle from up
    unfold InnerProductGeometry.angle
    rw [hinner 2, hnormPO, hnorm1, hF2, mul_one, mul_div_cancel_left₀ _ hs.ne']
    exact Real.arccos_cos hz.1.le hz.2.le
  · -- the azimuth is unique in `[0, 2π)`
    intro β hβ
    constructor
    · intro hβH
      have hne : s * Real.sin z ≠ 0 := (mul_pos hs hsinz).ne'
      have hAeq : A α = A β := smul_right_injective _ hne (hH.symm.trans hβH)
      have hc : Real.cos α = Real.cos β := by rw [← hA1, ← hA1, hAeq]
      have hs' : Real.sin α = Real.sin β := by rw [← hA0, ← hA0, hAeq]
      have h1 : Real.cos (β - α) = 1 := by
        rw [Real.cos_sub, ← hc, ← hs']
        linarith [Real.cos_sq_add_sin_sq α]
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
      have hπ := Real.pi_pos
      have hlt : (n : ℝ) < 1 := by nlinarith
      have hgt : -1 < (n : ℝ) := by nlinarith
      have hn0 : n = 0 := by
        have h1' : n < 1 := by exact_mod_cast hlt
        have h2' : -1 < n := by exact_mod_cast hgt
        omega
      rw [hn0] at hn
      simp at hn
      linarith
    · rintro rfl
      exact hH
  · intro t
    refine ⟨?_, ?_⟩
    · have h1 := (Real.hasDerivAt_cos t).smul_const (b 1)
      have h2 := (Real.hasDerivAt_sin t).smul_const (b 0)
      convert h1.add h2 using 1
      simp only [T]
      module
    · have key : crossProduct (fun i => A t i) (fun i => T t i) =
          (Real.cos t ^ 2 + Real.sin t ^ 2) • crossProduct (fun i => b 1 i) (fun i => b 0 i) := by
        funext i
        fin_cases i <;>
          simp [A, T, cross_apply, -Real.cos_sq_add_sin_sq, -Real.sin_sq_add_cos_sq] <;> ring
      rw [key, Real.cos_sq_add_sin_sq, one_smul, hcross']

end WantedExt.EarthScience
