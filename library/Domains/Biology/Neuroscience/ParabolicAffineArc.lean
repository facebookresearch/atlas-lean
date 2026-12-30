/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.OneThirdPowerLaw
public import MathlibExt.Interpolation.Bezier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The equi-affine arc length of a parabolic arc

For control points $c_0, c_1, c_2$ in the plane, the Bézier curve of degree two
$B(u) = (1 - u)^2 c_0 + 2u(1 - u) c_1 + u^2 c_2$, $0 \le u \le 1$, is the parabolic arc from $c_0$
to $c_2$ whose end tangents meet at $c_1$, and $c_0 c_1 c_2$ is its support triangle, of area
$A = |\det(c_1 - c_0, c_2 - c_0)| / 2$. Its equi-affine arc length is $2 A^{1/3}$. The tangent at
$B(u)$ splits it, by de Casteljau subdivision, into two parabolic arcs whose support triangles
have areas $u^3 A$ and $(1 - u)^3 A$, so the affine distance $2 A^{1/3}$ of the end line elements
is additive along a parabola.

## Main results

* `equiAffineLength_curve_two`: the equi-affine arc length of a parabolic arc is $2 A^{1/3}$.
* `curve_two_split`: splitting a parabolic arc by the tangent at one of its points.

## References

* [T. Flash and A. A. Handzel, *Affine differential geometry analysis of human arm movements*
  (Theorems 2 and 3 and the Lemma of Sect. 5.1)][flash2007affine] (not read; unverified)
-/

public section

namespace Domains.Biology.Neuroscience.ParabolicAffineArc

open Set MathlibExt.Interpolation.Bezier WantedExt.Biology.OneThirdPowerLawWanted

private theorem curve_two_eq (c : ℕ → EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    curve 2 c u = c 0 + (u • ((2 : ℝ) • (c 1 - c 0)) + u ^ 2 • (c 2 - (2 : ℝ) • c 1 + c 0)) := by
  ext i
  simp [curve, bernsteinPolynomial, Finset.sum_range_succ]
  ring

private theorem hasDerivAt_curve_two (c : ℕ → EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    HasDerivAt (curve 2 c) ((2 : ℝ) • (c 1 - c 0) + (2 * u) • (c 2 - (2 : ℝ) • c 1 + c 0)) u := by
  have h1 := HasDerivAt.smul_const (hasDerivAt_id' u) ((2 : ℝ) • (c 1 - c 0))
  have h2 := HasDerivAt.smul_const (hasDerivAt_pow 2 u) (c 2 - (2 : ℝ) • c 1 + c 0)
  rw [show curve 2 c = fun y => c 0 + (y • ((2 : ℝ) • (c 1 - c 0)) +
      y ^ 2 • (c 2 - (2 : ℝ) • c 1 + c 0)) from funext (curve_two_eq c)]
  exact (HasDerivAt.const_add (c 0) (HasDerivAt.add h1 h2)).congr_deriv (by simp)

private theorem derivWithin_curve_two (c : ℕ → EuclideanSpace ℝ (Fin 2)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    derivWithin (curve 2 c) (Icc 0 1) u =
      (2 : ℝ) • (c 1 - c 0) + (2 * u) • (c 2 - (2 : ℝ) • c 1 + c 0) :=
  (hasDerivAt_curve_two c u).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)

private theorem accel_curve_two (c : ℕ → EuclideanSpace ℝ (Fin 2)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    accel (curve 2 c) 0 1 u = (2 : ℝ) • (c 2 - (2 : ℝ) • c 1 + c 0) := by
  unfold accel
  rw [derivWithin_congr (fun s hs => derivWithin_curve_two c hs) (derivWithin_curve_two c hu)]
  have hv : HasDerivAt
      (fun s : ℝ => (2 : ℝ) • (c 1 - c 0) + (2 * s) • (c 2 - (2 : ℝ) • c 1 + c 0))
      ((2 : ℝ) • (c 2 - (2 : ℝ) • c 1 + c 0)) u :=
    (HasDerivAt.const_add ((2 : ℝ) • (c 1 - c 0)) (HasDerivAt.smul_const
      (HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id' u)) (c 2 - (2 : ℝ) • c 1 + c 0))).congr_deriv
      (by simp)
  exact hv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)

/-- **Equi-affine arc length of a parabolic arc.** For points $c_0, c_1, c_2$ in the plane, the
Bézier curve of degree two $B(u) = (1 - u)^2 c_0 + 2u(1 - u) c_1 + u^2 c_2$, $0 \le u \le 1$, the
parabolic arc from $c_0$ to $c_2$ whose end tangents meet at $c_1$, has equi-affine arc length
$\int_0^1 |\det(B'(u), B''(u))|^{1/3} \, du = 2 A^{1/3}$, where
$A = |\det(c_1 - c_0, c_2 - c_0)| / 2$ is the area of its support triangle $c_0 c_1 c_2$. Both
sides are $0$ when the three points are collinear.

Source: Derived here from the repository page
[Affine arc length of a parabolic arc and its maximality](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/neural-dynamics-connectivity-inference-and-network-statistics/equi-affine-geometry-of-hand-trajectories/affine-arc-length-of-a-parabolic-arc-and-its-maximality.md),
which credits [T. Flash and A. A. Handzel, *Affine differential geometry analysis of human arm
movements* (Theorems 2 and 3 and the Lemma of Sect. 5.1)][flash2007affine] (not read;
unverified). -/
theorem equiAffineLength_curve_two (c : ℕ → EuclideanSpace ℝ (Fin 2)) :
    equiAffineLength (curve 2 c) 0 1 1 =
      2 * (|planarDet (c 1 - c 0) (c 2 - c 0)| / 2) ^ (1 / 3 : ℝ) := by
  have hpd : ∀ v w : EuclideanSpace ℝ (Fin 2), planarDet v w = v 0 * w 1 - v 1 * w 0 :=
    fun _ _ => Matrix.det_fin_two_of _ _ _ _
  set D := planarDet (c 1 - c 0) (c 2 - c 0) with hD
  have hdet : ∀ u ∈ Icc (0 : ℝ) 1,
      planarDet (derivWithin (curve 2 c) (Icc 0 1) u) (accel (curve 2 c) 0 1 u) = 4 * D := by
    intro u hu
    rw [derivWithin_curve_two c hu, accel_curve_two c hu, hD, hpd, hpd]
    simp
    ring
  have hint : equiAffineLength (curve 2 c) 0 1 1 = |4 * D| ^ (1 / 3 : ℝ) := by
    unfold equiAffineLength
    rw [intervalIntegral.integral_congr (g := fun _ => |4 * D| ^ (1 / 3 : ℝ)) fun u hu => ?_]
    · simp
    · rw [uIcc_of_le zero_le_one] at hu
      simp only [equiAffineSpeed, hdet u hu]
  rw [hint, show |4 * D| = 8 * (|D| / 2) by rw [abs_mul]; norm_num; ring,
    Real.mul_rpow (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
    show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]

/-- **Splitting a parabolic arc by a tangent.** Let $B$ be the Bézier curve of degree two with
control points $c_0, c_1, c_2$ in the plane, the parabolic arc from $c_0$ to $c_2$ whose end
tangents meet at $c_1$. Let $0 \le u \le 1$, $m = B(u)$, $q = (1 - u) c_0 + u c_1$ and
$q' = (1 - u) c_1 + u c_2$, points of the lines $c_0 c_1$ and $c_1 c_2$, and let $A$ be the area of
the triangle $c_0 c_1 c_2$. The de Casteljau subdivision of $B$ at $u$ gives the parabolic arcs
with control points $c_0, q, m$ and $m, q', c_2$, which are $s \mapsto B(us)$ and
$s \mapsto B(u + (1 - u)s)$, the parts of $B$ before and after $m$. Then:

1. $m = (1 - u) q + u q'$ and the velocity of $B$ at $u$ is $2 (q' - q)$, so the tangent line at
   $m$ meets the lines $c_0 c_1$ and $c_1 c_2$ at $q$ and $q'$;
2. $q$, $m$ and $q'$ are the points of the de Casteljau triangle of $B$ at $u$ that the
   subdivision uses;
3. the support triangles $c_0 q m$ and $m q' c_2$ of the two parts have areas $u^3 A$ and
   $(1 - u)^3 A$;
4. the affine distances $2 A^{1/3}$ of these support triangles add up to that of $c_0 c_1 c_2$;
5. the equi-affine arc lengths of the two parts add up to that of $B$.

Source: Derived here from the repository page
[Affine arc length of a parabolic arc and its maximality](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/neural-dynamics-connectivity-inference-and-network-statistics/equi-affine-geometry-of-hand-trajectories/affine-arc-length-of-a-parabolic-arc-and-its-maximality.md),
which credits [T. Flash and A. A. Handzel, *Affine differential geometry analysis of human arm
movements* (Theorems 2 and 3 and the Lemma of Sect. 5.1)][flash2007affine] (not read;
unverified). -/
theorem curve_two_split (c : ℕ → EuclideanSpace ℝ (Fin 2)) (q q' m : EuclideanSpace ℝ (Fin 2))
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hm : m = curve 2 c u)
    (hq : q = (1 - u) • c 0 + u • c 1) (hq' : q' = (1 - u) • c 1 + u • c 2) :
    (m = (1 - u) • q + u • q' ∧
        derivWithin (curve 2 c) (Icc 0 1) u = (2 : ℝ) • (q' - q)) ∧
      (deCasteljau u c 1 = q ∧ deCasteljau u c 2 = m ∧
        deCasteljau u (fun i => c (i + 1)) 1 = q') ∧
      |planarDet (q - c 0) (m - c 0)| / 2 = u ^ 3 * (|planarDet (c 1 - c 0) (c 2 - c 0)| / 2) ∧
      |planarDet (q' - m) (c 2 - m)| / 2 =
        (1 - u) ^ 3 * (|planarDet (c 1 - c 0) (c 2 - c 0)| / 2) ∧
      2 * (|planarDet (q - c 0) (m - c 0)| / 2) ^ (1 / 3 : ℝ) +
          2 * (|planarDet (q' - m) (c 2 - m)| / 2) ^ (1 / 3 : ℝ) =
        2 * (|planarDet (c 1 - c 0) (c 2 - c 0)| / 2) ^ (1 / 3 : ℝ) ∧
      equiAffineLength (curve 2 fun j => deCasteljau u c j) 0 1 1 +
          equiAffineLength (curve 2 fun j => deCasteljau u (fun i => c (i + j)) (2 - j)) 0 1 1 =
        equiAffineLength (curve 2 c) 0 1 1 := by
  have hpd : ∀ v w : EuclideanSpace ℝ (Fin 2), planarDet v w = v 0 * w 1 - v 1 * w 0 :=
    fun _ _ => Matrix.det_fin_two_of _ _ _ _
  have hv0 : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have hdc1 : deCasteljau u c 1 = q := by
    rw [hq]
    simp [deCasteljau]
  have hdc2 : deCasteljau u c 2 = m := by
    rw [hm, deCasteljau_eq_curve]
  have hdc1' : deCasteljau u (fun i => c (i + 1)) 1 = q' := by
    rw [hq']
    simp [deCasteljau]
  have harea1 : |planarDet (q - c 0) (m - c 0)| / 2 =
      u ^ 3 * (|planarDet (c 1 - c 0) (c 2 - c 0)| / 2) := by
    have h : planarDet (q - c 0) (m - c 0) = u ^ 3 * planarDet (c 1 - c 0) (c 2 - c 0) := by
      rw [hpd, hpd, hm, hq, curve_two_eq]
      simp
      ring
    rw [h, abs_mul, abs_of_nonneg (pow_nonneg hu0 3)]
    ring
  have harea2 : |planarDet (q' - m) (c 2 - m)| / 2 =
      (1 - u) ^ 3 * (|planarDet (c 1 - c 0) (c 2 - c 0)| / 2) := by
    have h : planarDet (q' - m) (c 2 - m) = (1 - u) ^ 3 * planarDet (c 1 - c 0) (c 2 - c 0) := by
      rw [hpd, hpd, hm, hq', curve_two_eq]
      simp
      ring
    rw [h, abs_mul, abs_of_nonneg (pow_nonneg hv0 3)]
    ring
  have hdist : 2 * (|planarDet (q - c 0) (m - c 0)| / 2) ^ (1 / 3 : ℝ) +
      2 * (|planarDet (q' - m) (c 2 - m)| / 2) ^ (1 / 3 : ℝ) =
      2 * (|planarDet (c 1 - c 0) (c 2 - c 0)| / 2) ^ (1 / 3 : ℝ) := by
    rw [harea1, harea2, Real.mul_rpow (pow_nonneg hu0 3) (by positivity),
      Real.mul_rpow (pow_nonneg hv0 3) (by positivity),
      show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hu0 (by norm_num),
      Real.pow_rpow_inv_natCast hv0 (by norm_num)]
    ring
  refine ⟨⟨?_, ?_⟩, ⟨hdc1, hdc2, hdc1'⟩, harea1, harea2, hdist, ?_⟩
  · rw [hm, hq, hq', curve_two_eq]
    ext i
    simp
    ring
  · rw [derivWithin_curve_two c ⟨hu0, hu1⟩, hq, hq']
    ext i
    simp
    ring
  · rw [equiAffineLength_curve_two, equiAffineLength_curve_two, equiAffineLength_curve_two]
    change 2 * (|planarDet (deCasteljau u c 1 - c 0) (deCasteljau u c 2 - c 0)| / 2) ^ (1 / 3 : ℝ) +
        2 * (|planarDet (deCasteljau u (fun i => c (i + 1)) 1 - deCasteljau u c 2)
          (c 2 - deCasteljau u c 2)| / 2) ^ (1 / 3 : ℝ) = _
    rw [hdc1, hdc2, hdc1']
    exact hdist

end Domains.Biology.Neuroscience.ParabolicAffineArc
