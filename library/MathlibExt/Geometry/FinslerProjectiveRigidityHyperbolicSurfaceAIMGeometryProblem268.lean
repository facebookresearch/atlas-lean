/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Finsler
public import MathlibExt.Geometry.Manifold.Riemannian.Curvature
public import Mathlib.Order.Hom.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Topology.EMetricSpace.BoundedVariation
import MathlibExt.Analysis.Convex.SecondOrderCondition
import MathlibExt.Geometry.Manifold.Instances.QuotientManifold
import MathlibExt.Geometry.Manifold.Riemannian.MetricOfSmoothPairings

/-!
# Projectively equivalent Finsler metrics on a closed hyperbolic surface

This module states the question whether two Finsler metrics on a closed surface carrying a
hyperbolic metric, such that every geodesic of the first is up to an orientation-preserving
reparametrization a geodesic of the second, differ by a positive factor and a closed 1-form, and
proves that the answer is negative.

All declarations below are in the namespace
`MathlibExt.Geometry.FinslerProjectiveRigidityHyperbolicSurfaceAIMGeometryProblem268Wanted`.

## Main definitions

* `E2`: the Euclidean plane, the model space of surfaces.
* `CarriesHyperbolicMetric`: the surface carries a `C^∞` Riemannian metric of constant sectional
  curvature `-1`.
* `IsClosedOneForm`: a function on the tangent bundle that near every point is the differential of
  a `C^∞` function.
* `GeodesicsAreGeodesics`: every geodesic of the first Finsler metric becomes a geodesic of the
  second after composition with an order isomorphism of the real line.
* `projectiveRigidity`: the proposition that on every compact connected Hausdorff `C^∞` surface
  carrying a hyperbolic metric, for all Finsler metrics `F₁` and `F₂` with
  `GeodesicsAreGeodesics F₁ F₂`, there are a constant `c > 0` and a closed 1-form `β` with
  `F₁ = c F₂ + β`.

## Main results

* `projectiveRigidity_refuted`: the proposition `projectiveRigidity` is false.

## Proof

The surface is the quotient of the upper half-plane by the matrices `x + y i + z j + w k` of
determinant one with integers `x ≡ 1` and `y, z, w ≡ 0` modulo three, where `i² = 3` and
`j² = -1`. The group is discrete and acts freely. Minkowski's convex body theorem and the
anisotropy of the form `x² - 3 y² + z² - 3 w²` show that the quotient is compact, and a chart
computation shows that the hyperbolic metric of the half-plane descends to it.

In a disc of a chart, with a scaled coordinate `x`, the first metric `F₁` is the round metric
`2 |dx| / (1 + |x|²)` for `|x| < 3`; elsewhere it is a conformal multiple of the hyperbolic
metric. The second metric `F₂` is `F₁` plus a Crofton integral
`∫ κ(r² + s²) |a - s b| ds`, where `κ` is a smooth density vanishing on `[1, ∞)`,
`r = (|x|² - 1) / (2 |x|)`, `a = dr` and `b` is the differential of the polar angle. The
perturbation is supported in an annulus, is a seminorm on each tangent space, and is smooth off
the zero section.

Off the annulus the two distances agree locally. Near a point of the annulus, gnomonic coordinates
turn the great circles into straight lines, and each direction has a calibrating function for `F₁`,
an arctangent, and one for the perturbation, an integral over lines weighted by the sign with which
they cross that direction. The calibrations bound both distances below, and straight segments attain
them. Hence, when the distance of `F₁` is additive along three nearby points, the points lie in
order on a segment and the distance of `F₂` is additive too. A curve along which the distance of
`F₂` is locally additive and comparable to the parameter has a unit speed reparametrization, so
every geodesic of `F₁` is, up to parametrization, a geodesic of `F₂`.

If `F₁ = c F₂ + β` with `β` a closed 1-form, then `F₁ = c F₂`, since both metrics are reversible
and `β` is odd. At the centre of the disc `F₁ = F₂`, so `c = 1`; but `F₁ < F₂` on a radial vector
at a point of the unit circle, a contradiction.

Source: AIM workshop Geodesics (Tianjin, 2010), problem list by K. Burns and V. S. Matveev,
Question 10.1.3 (not read; unverified); the same question is Question 10.1.3 of K. Burns and
V. S. Matveev, Open problems and questions about geodesics, Ergodic Theory Dynam. Systems 41
(2021), 641-684 (not read; unverified). UnsolvedMath record UM-20001930 (`AIM-GEOMETRY-0268`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Resolution: J. Lang, Projectively equivalent Finsler metrics on surfaces of negative Euler
characteristic, J. Topol. Anal. 14 (2022), no. 1, 287-296 (not read; unverified),
arXiv:1908.02701, Example 1 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Geometry.FinslerProjectiveRigidityHyperbolicSurfaceAIMGeometryProblem268Wanted

open Bundle Manifold Set
open scoped Manifold ContDiff

/-- The Euclidean plane, the model space of surfaces. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- `M` carries a hyperbolic metric: a `C^∞` Riemannian metric of constant sectional curvature
`-1`. -/
def CarriesHyperbolicMetric (M : Type) [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold (𝓡 2) ∞ M] : Prop :=
  ∃ g : ContMDiffRiemannianMetric (𝓡 2) ∞ E2 (fun x : M ↦ TangentSpace (𝓡 2) x),
    letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
    ∀ (x : M) (u v : TangentSpace (𝓡 2) x), LinearIndependent ℝ ![u, v] →
      sectionalCurvature (𝓡 2) x u v = -1

/-- `β : TM → ℝ` is a closed 1-form: near every point it is the differential of a `C^∞`
function. -/
def IsClosedOneForm {M : Type} [TopologicalSpace M] [ChartedSpace E2 M]
    (β : TangentBundle (𝓡 2) M → ℝ) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ f : M → ℝ, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ f U ∧
    ∀ y ∈ U, ∀ w : TangentSpace (𝓡 2) y, β ⟨y, w⟩ = mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f y w

/-- Every unparameterized geodesic of `F₁` is a geodesic of `F₂`: an orientation-preserving
reparametrization of each `F₁`-geodesic is an `F₂`-geodesic. -/
def GeodesicsAreGeodesics {M : Type} [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold (𝓡 2) ∞ M] (F₁ F₂ : FinslerMetric (𝓡 2) M) : Prop :=
  ∀ γ : ℝ → M, F₁.IsGeodesic γ → ∃ φ : ℝ ≃o ℝ, F₂.IsGeodesic (γ ∘ φ)

/-- Question 10.1.3, in the list's formulation for closed surfaces carrying a hyperbolic metric:
if every unparameterized geodesic of a Finsler metric `F₁` is a geodesic of a Finsler metric `F₂`,
then `F₁ = c F₂ + β` for a constant `c > 0` and a closed 1-form `β`. -/
def projectiveRigidity : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M], CarriesHyperbolicMetric M →
    ∀ F₁ F₂ : FinslerMetric (𝓡 2) M, GeodesicsAreGeodesics F₁ F₂ →
      ∃ c : ℝ, 0 < c ∧ ∃ β : TangentBundle (𝓡 2) M → ℝ, IsClosedOneForm β ∧
        ∀ v : TangentBundle (𝓡 2) M, F₁ v = c * F₂ v + β v

end MathlibExt.Geometry.FinslerProjectiveRigidityHyperbolicSurfaceAIMGeometryProblem268Wanted

end

noncomputable section

namespace MathlibExt.Geometry.FinslerProjectiveRigidityHyperbolicSurfaceAIMGeometryProblem268Wanted

/-! ### An arithmetic group acting freely on the upper half-plane -/

section

open Matrix MatrixGroups UpperHalfPlane

/-- The matrix of the quaternion `x + y i + z j + w k` with `i² = 3`, `j² = -1`. -/
private def quatMat (x y z w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x + y * √3, z + w * √3; -z + w * √3, x - y * √3]

private theorem quatMat_mul (x y z w x' y' z' w' : ℝ) :
    quatMat x y z w * quatMat x' y' z' w' =
      quatMat (x * x' + 3 * y * y' - z * z' + 3 * w * w') (x * y' + y * x' + z * w' - w * z')
        (x * z' + z * x' + 3 * y * w' - 3 * w * y') (x * w' + w * x' + y * z' - z * y') := by
  have h : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatMat, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (y * y' + w * w') * h
  · linear_combination (y * w' - w * y') * h
  · linear_combination (w * y' - y * w') * h
  · linear_combination (y * y' + w * w') * h

private theorem quatMat_det (x y z w : ℝ) :
    (quatMat x y z w).det = x ^ 2 - 3 * y ^ 2 + z ^ 2 - 3 * w ^ 2 := by
  have h : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  simp only [quatMat, Matrix.det_fin_two_of]
  linear_combination (-(y ^ 2) - w ^ 2) * h

/-- Level-three congruence condition on integer quaternion matrices (`det = 1` is in `fuchs`). -/
private def IsQuat (g : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ x y z w : ℤ, g = quatMat (1 + 3 * x) (3 * y) (3 * z) (3 * w)

private theorem IsQuat.mul {g h : Matrix (Fin 2) (Fin 2) ℝ} (hg : IsQuat g) (hh : IsQuat h) :
    IsQuat (g * h) := by
  obtain ⟨x, y, z, w, rfl⟩ := hg
  obtain ⟨x', y', z', w', rfl⟩ := hh
  refine ⟨x + x' + 3 * x * x' + 9 * y * y' - 3 * z * z' + 9 * w * w',
    (1 + 3 * x) * y' + y * (1 + 3 * x') + 3 * z * w' - 3 * w * z',
    (1 + 3 * x) * z' + z * (1 + 3 * x') + 9 * y * w' - 9 * w * y',
    (1 + 3 * x) * w' + w * (1 + 3 * x') + 3 * y * z' - 3 * z * y', ?_⟩
  rw [quatMat_mul]
  push_cast
  congr 1 <;> ring

private theorem IsQuat.adjugate {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : IsQuat g) :
    IsQuat g.adjugate := by
  obtain ⟨x, y, z, w, rfl⟩ := hg
  refine ⟨x, -y, -z, -w, ?_⟩
  simp only [quatMat, Matrix.adjugate_fin_two_of]
  push_cast
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The torsion-free arithmetic group. -/
private def fuchs : Subgroup SL(2, ℝ) where
  carrier := {g | IsQuat g.1}
  mul_mem' {a b} ha hb := by
    change IsQuat (a * b).1
    rw [Matrix.SpecialLinearGroup.coe_mul]
    exact IsQuat.mul ha hb
  one_mem' := ⟨0, 0, 0, 0, by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quatMat]⟩
  inv_mem' {a} ha := by
    change IsQuat (a⁻¹).1
    rw [Matrix.SpecialLinearGroup.coe_inv]
    exact IsQuat.adjugate ha

private theorem int_eq_zero_of_abs_lt {x : ℤ} {c : ℝ} (hc : c ≤ 1) (h : |(x : ℝ)| < c) : x = 0 := by
  have : |(x : ℝ)| < 1 := h.trans_le hc
  exact Int.abs_lt_one_iff.mp (by exact_mod_cast this)

private instance fuchs_discrete : DiscreteTopology fuchs := by
  apply discreteTopology_of_isOpen_singleton_one
  have hU : IsOpen {g : SL(2, ℝ) | |g.1 0 0 - 1| < 1 ∧ |g.1 1 1 - 1| < 1 ∧ |g.1 0 1| < 1 ∧
      |g.1 1 0| < 1} := by
    have h (i j : Fin 2) : Continuous fun g : SL(2, ℝ) => g.1 i j :=
      (continuous_subtype_val.matrix_elem i j)
    exact ((isOpen_lt ((h 0 0).sub continuous_const).abs continuous_const).inter
      ((isOpen_lt ((h 1 1).sub continuous_const).abs continuous_const).inter
      ((isOpen_lt (h 0 1).abs continuous_const).inter (isOpen_lt (h 1 0).abs continuous_const))))
  convert hU.preimage (continuous_subtype_val : Continuous ((↑) : fuchs → SL(2, ℝ))) using 1
  ext g
  constructor
  · rintro rfl
    simp
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨g, x, y, z, w, hg⟩ := g
    simp only [hg, quatMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2 h3 h4
    have h3s : (1 : ℝ) < √3 := by
      rw [Real.lt_sqrt] <;> norm_num
    rw [abs_lt] at h1 h2 h3 h4
    have hx : x = 0 :=
      int_eq_zero_of_abs_lt (c := 1) le_rfl (by rw [abs_lt]; constructor <;> linarith)
    have hz : z = 0 :=
      int_eq_zero_of_abs_lt (c := 1) le_rfl (by rw [abs_lt]; constructor <;> linarith)
    have hy : y = 0 := by
      apply int_eq_zero_of_abs_lt (c := 1) le_rfl
      by_contra hcon
      rw [not_lt, le_abs] at hcon
      rcases hcon with hcon | hcon <;> nlinarith
    have hw : w = 0 := by
      apply int_eq_zero_of_abs_lt (c := 1) le_rfl
      by_contra hcon
      rw [not_lt, le_abs] at hcon
      rcases hcon with hcon | hcon <;> nlinarith
    subst hx hy hz hw
    apply Subtype.ext
    apply Subtype.ext
    change g.1 = 1
    rw [hg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quatMat]

private theorem fuchs_free {g : SL(2, ℝ)} (hg : g ∈ fuchs) {τ : ℍ} (h : g • τ = τ) : g = 1 := by
  obtain ⟨x, y, z, w, hg⟩ := hg
  have hdet : g.1.det = 1 := g.2
  rw [hg, quatMat_det] at hdet
  set c : ℝ := -(3 * z) + 3 * w * √3 with hc
  set d : ℝ := 1 + 3 * x - 3 * y * √3 with hd
  set a : ℝ := 1 + 3 * x + 3 * y * √3 with ha
  set b : ℝ := 3 * z + 3 * w * √3 with hb
  have hdet' : a * d - b * c = 1 := by
    have h2 : g.1.det = 1 := g.2
    rw [hg, quatMat, Matrix.det_fin_two_of] at h2
    exact h2
  have h1 := congrArg (fun t : ℍ => (t : ℂ)) h
  simp only [UpperHalfPlane.coe_specialLinearGroup_apply] at h1
  have e00 : g 0 0 = a := by rw [hg]; simp [quatMat, ha]
  have e01 : g 0 1 = b := by rw [hg]; simp [quatMat, hb]
  have e10 : g 1 0 = c := by rw [hg]; simp [quatMat, hc]
  have e11 : g 1 1 = d := by rw [hg]; simp [quatMat, hd]
  rw [e00, e01, e10, e11] at h1
  have hne : ((c : ℂ) * τ + d) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) τ
    simpa [UpperHalfPlane.denom, e10, e11] using this
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
  rw [div_eq_iff hne] at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, coe_re, Complex.ofReal_im, coe_im,
    zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero] at hre him
  have hq := τ.im_pos
  have him' : a = c * τ.re + d + τ.re * c := by
    have : τ.im * (a - (c * τ.re + d + τ.re * c)) = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hq.ne'
    · linarith
  have key : (1 + 3 * (x : ℝ)) ^ 2 + (c * τ.im) ^ 2 = 1 := by
    have hs : (1 + 3 * (x : ℝ)) = d + c * τ.re := by linarith
    have hb' : b = -(c * τ.im ^ 2) - c * τ.re ^ 2 := by
      rw [him'] at hre; nlinarith
    rw [hs]
    rw [him', hb'] at hdet'
    linarith
  have hx1 : (1 + 3 * x) ^ 2 ≤ 1 := by
    have : (1 + 3 * (x : ℝ)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (c * τ.im)]
    exact_mod_cast this
  have hx : x = 0 := by
    have h1 : 1 + 3 * x ≤ 1 := by nlinarith
    have h2 : -1 ≤ 1 + 3 * x := by nlinarith
    omega
  have hc0 : c = 0 := by
    rw [hx] at key
    have : (c * τ.im) ^ 2 = 0 := by push_cast at key; linarith
    have := pow_eq_zero_iff (two_ne_zero) |>.mp this
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hq.ne'
  have had : a = d := by rw [him', hc0]; ring
  have hb0 : b = 0 := by rw [hc0, had] at hre; linarith
  apply Subtype.ext
  rw [hg]
  have ha1 : a = 1 := by rw [hx] at ha hd; push_cast at ha hd; linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatMat]
  · linarith
  · linarith
  · linarith
  · linarith

private instance fuchs_isCancelSMul : IsCancelSMul fuchs ℍ where
  right_cancel' a b x h := by
    have h1 : (b⁻¹ * a : fuchs) • x = x := by rw [mul_smul, h, inv_smul_smul]
    have h2 : ((b⁻¹ * a : fuchs) : SL(2, ℝ)) = 1 := fuchs_free (b⁻¹ * a).2 h1
    have h3 : b⁻¹ * a = 1 := Subtype.ext h2
    exact (inv_mul_eq_one.mp h3).symm

end

/-! ### The orbit space of the arithmetic group is compact -/

section

open Matrix MatrixGroups UpperHalfPlane MeasureTheory

/-- The linear map sending quaternion coordinates to the entries of `quatMat x y z w * g`. -/
private def coordMat (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, √3 * a, c, √3 * c; b, √3 * b, d, √3 * d; c, -√3 * c, -a, √3 * a;
    d, -√3 * d, -b, √3 * b]

private theorem coordMat_det (a b c d : ℝ) :
    (coordMat a b c d).det = -(12 * (a * d - b * c) ^ 2) := by
  have h : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  simp [coordMat, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  linear_combination (-4 * (a * d - b * c) ^ 2) * h

/-- Minkowski's theorem: some nonzero integral quaternion times `g` has entries at most two. -/
private theorem exists_quat_small (g : SL(2, ℝ)) : ∃ v : Fin 4 → ℤ, v ≠ 0 ∧
    ∀ i j, |(quatMat (v 0) (v 1) (v 2) (v 3) * g.1) i j| ≤ 2 := by
  set T := coordMat (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1) with hT
  have hg : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  have hdet : |T.det| = 12 := by
    rw [hT, coordMat_det, hg]; norm_num
  have hdet0 : LinearMap.det T.toLin' ≠ 0 := by
    rw [LinearMap.det_toLin']
    intro h0
    rw [h0] at hdet
    norm_num at hdet
  let b := Pi.basisFun ℝ (Fin 4)
  let S : Set (Fin 4 → ℝ) := T.toLin' ⁻¹' (Set.Icc (fun _ => -2) (fun _ => 2))
  have hvol : volume S = ENNReal.ofReal (256 / 12) := by
    rw [Measure.addHaar_preimage_linearMap _ hdet0, LinearMap.det_toLin', abs_inv, hdet,
      Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg (by intros; norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    norm_num
  have hF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico]
    simp
  have hlt : volume (ZSpan.fundamentalDomain b) * 2 ^ (Module.finrank ℝ (Fin 4 → ℝ)) <
      volume S := by
    rw [hF, hvol, Module.finrank_fin_fun, one_mul,
      show (2 : ENNReal) ^ 4 = ENNReal.ofReal 16 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [S, Set.mem_preimage, map_neg, Set.mem_Icc, Pi.le_def, Pi.neg_apply] at hx ⊢
    exact ⟨fun i => by linarith [hx.2 i], fun i => by linarith [hx.1 i]⟩
  have hconv : Convex ℝ S := (convex_Icc _ _).linear_preimage _
  have hcount : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hsymm hconv hlt
  have hmem : (x : Fin 4 → ℝ) ∈ Submodule.span ℤ (Set.range b) := x.2
  rw [b.mem_span_iff_repr_mem ℤ] at hmem
  choose v hv using hmem
  have hv' : ∀ i, (x : Fin 4 → ℝ) i = v i := fun i => by
    have := hv i
    simp [b] at this
    exact this.symm
  refine ⟨v, ?_, ?_⟩
  · rintro rfl
    apply hx0
    apply Subtype.ext
    funext i
    rw [hv' i]
    simp
  · have h1 : ∀ i, |(T *ᵥ (x : Fin 4 → ℝ)) i| ≤ 2 := by
      intro i
      simp only [S, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Matrix.toLin'_apply] at hx
      exact abs_le.mpr ⟨hx.1 i, hx.2 i⟩
    have e0 := h1 0
    have e1 := h1 1
    have e2 := h1 2
    have e3 := h1 3
    simp only [hT, coordMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv'] at e0 e1 e2 e3
    simp only [Fin.isValue, neg_mul, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one, cons_val] at e0 e1 e2 e3
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [quatMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one]
    · refine le_of_eq_of_le (congrArg abs ?_) e0; ring
    · refine le_of_eq_of_le (congrArg abs ?_) e1; ring
    · refine le_of_eq_of_le (congrArg abs ?_) e2; ring
    · refine le_of_eq_of_le (congrArg abs ?_) e3; ring

/-- The integral norm form. -/
private def qnorm (v : Fin 4 → ℤ) : ℤ := v 0 ^ 2 - 3 * v 1 ^ 2 + v 2 ^ 2 - 3 * v 3 ^ 2

private theorem three_dvd_of_sq_add {a b : ℤ} (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) : 3 ∣ a ∧ 3 ∣ b := by
  have h1 : ((a : ZMod 3)) ^ 2 + (b : ZMod 3) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) 3).mpr (by exact_mod_cast h)
    exact_mod_cast this
  have key : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha, hb⟩ := key _ _ h1
  exact ⟨by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha,
    by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hb⟩

/-- The norm form is anisotropic. -/
private theorem qnorm_ne_zero {v : Fin 4 → ℤ} (hv : v ≠ 0) : qnorm v ≠ 0 := by
  have key : ∀ n : ℕ, ∀ x y z w : ℤ, x.natAbs + y.natAbs + z.natAbs + w.natAbs ≤ n →
      x ^ 2 + z ^ 2 = 3 * (y ^ 2 + w ^ 2) → x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
    intro n
    induction n with
    | zero => intro x y z w h _; omega
    | succ n ih =>
      intro x y z w hn h
      obtain ⟨⟨x', rfl⟩, ⟨z', rfl⟩⟩ := three_dvd_of_sq_add ⟨_, h⟩
      have h2 : y ^ 2 + w ^ 2 = 3 * (x' ^ 2 + z' ^ 2) := by linarith
      obtain ⟨⟨y', rfl⟩, ⟨w', rfl⟩⟩ := three_dvd_of_sq_add ⟨_, h2⟩
      have h3 : x' ^ 2 + z' ^ 2 = 3 * (y' ^ 2 + w' ^ 2) := by linarith
      by_cases h0 : x' = 0 ∧ y' = 0 ∧ z' = 0 ∧ w' = 0
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0; simp
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := ih x' y' z' w' (by omega) h3
        simp
  intro h
  apply hv
  obtain ⟨h0, h1, h2, h3⟩ := key _ (v 0) (v 1) (v 2) (v 3) le_rfl (by unfold qnorm at h; linarith)
  funext i
  fin_cases i <;> simpa

private theorem quatMat_int_det (v : Fin 4 → ℤ) :
    (quatMat (v 0) (v 1) (v 2) (v 3)).det = qnorm v := by
  rw [quatMat_det, qnorm]; push_cast; ring

/-- The conjugate quaternion. -/
private def qconj (v : Fin 4 → ℤ) : Matrix (Fin 2) (Fin 2) ℝ := quatMat (v 0) (-v 1) (-v 2) (-v 3)

private theorem qconj_det (v : Fin 4 → ℤ) : (qconj v).det = qnorm v := by
  rw [qconj, quatMat_det, qnorm]; push_cast; ring

private theorem qnorm_div {n : ℤ} (h0 : n ≠ 0) (h : |n| ≤ 8) : ∃ m : ℤ, 840 = m * n := by
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  interval_cases n
  · exact ⟨-105, by norm_num⟩
  · exact ⟨-120, by norm_num⟩
  · exact ⟨-140, by norm_num⟩
  · exact ⟨-168, by norm_num⟩
  · exact ⟨-210, by norm_num⟩
  · exact ⟨-280, by norm_num⟩
  · exact ⟨-420, by norm_num⟩
  · exact ⟨-840, by norm_num⟩
  · exact absurd rfl h0
  · exact ⟨840, by norm_num⟩
  · exact ⟨420, by norm_num⟩
  · exact ⟨280, by norm_num⟩
  · exact ⟨210, by norm_num⟩
  · exact ⟨168, by norm_num⟩
  · exact ⟨140, by norm_num⟩
  · exact ⟨120, by norm_num⟩
  · exact ⟨105, by norm_num⟩

/-- Congruent quaternions of the same small norm differ by a matrix satisfying `IsQuat`. -/
private theorem isQuat_of_congr {u v : Fin 4 → ℤ} (h0 : qnorm u ≠ 0) (h8 : |qnorm u| ≤ 8)
    (huv : ∀ i, (2520 : ℤ) ∣ v i - u i) :
    IsQuat ((qnorm u : ℝ)⁻¹ • (qconj u * quatMat (v 0) (v 1) (v 2) (v 3))) := by
  obtain ⟨m, hm⟩ := qnorm_div h0 h8
  choose d hd using huv
  have h0' : (qnorm u : ℝ) ≠ 0 := by exact_mod_cast h0
  have hv : ∀ i, (v i : ℝ) = u i + 3 * (m * qnorm u) * d i := by
    intro i
    have : v i = u i + 2520 * d i := by linarith [hd i]
    have hm' : ((840 : ℤ) : ℝ) = m * qnorm u := by exact_mod_cast hm
    rw [this]; push_cast; push_cast at hm'; rw [← hm']; ring
  refine ⟨m * (u 0 * d 0 - 3 * u 1 * d 1 + u 2 * d 2 - 3 * u 3 * d 3),
    m * (u 0 * d 1 - u 1 * d 0 - u 2 * d 3 + u 3 * d 2),
    m * (u 0 * d 2 - u 2 * d 0 - 3 * u 1 * d 3 + 3 * u 3 * d 1),
    m * (u 0 * d 3 - u 3 * d 0 - u 1 * d 2 + u 2 * d 1), ?_⟩
  have hn : (qnorm u : ℝ) = (u 0 : ℝ) ^ 2 - 3 * (u 1 : ℝ) ^ 2 + (u 2 : ℝ) ^ 2 -
      3 * (u 3 : ℝ) ^ 2 := by rw [qnorm]; push_cast; ring
  rw [inv_smul_eq_iff₀ h0', qconj, quatMat_mul, hv, hv, hv, hv]
  have hs (r a b c e : ℝ) : r • quatMat a b c e = quatMat (r * a) (r * b) (r * c) (r * e) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quatMat] <;> ring
  rw [hs]
  push_cast
  congr 1
  · linear_combination -hn
  · ring
  · ring
  · ring

/-- Every element of `SL(2, ℝ)` can be moved into a fixed bounded set. -/
private theorem exists_bdd_repr :
    ∃ C : ℝ, ∀ g : SL(2, ℝ), ∃ γ ∈ fuchs, ∀ i j, |(γ * g).1 i j| ≤ C := by
  let Key := (Set.Icc (-8 : ℤ) 8) × (Fin 4 → ZMod 2520)
  let P : Key → (Fin 4 → ℤ) → Prop := fun k u =>
    u ≠ 0 ∧ qnorm u = k.1 ∧ ∀ i, ((u i : ℤ) : ZMod 2520) = k.2 i
  classical
  let rep : Key → Fin 4 → ℤ := fun k => if h : ∃ u, P k u then h.choose else 0
  have hrep : ∀ k u, P k u → P k (rep k) := by
    intro k u hu
    have h : ∃ u, P k u := ⟨u, hu⟩
    simp only [rep, dite_eq_left h]
    exact h.choose_spec
  let B : Key → ℝ := fun k => ∑ i, ∑ j, |((qnorm (rep k) : ℝ)⁻¹ • qconj (rep k)) i j|
  obtain ⟨C, hC⟩ := (Set.finite_range B).bddAbove
  refine ⟨C * 2 + C * 2, fun g => ?_⟩
  obtain ⟨v, hv0, hv⟩ := exists_quat_small g
  have hn0 := qnorm_ne_zero hv0
  have hn8 : |qnorm v| ≤ 8 := by
    have h1 : ((quatMat (v 0) (v 1) (v 2) (v 3)) * g.1).det = qnorm v := by
      rw [Matrix.det_mul, quatMat_int_det, g.2, mul_one]
    rw [Matrix.det_fin_two] at h1
    have h2 : |(qnorm v : ℝ)| ≤ 8 := by
      rw [← h1]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := mul_le_mul (hv 0 0) (hv 1 1) (abs_nonneg _) (by norm_num)
      have := mul_le_mul (hv 0 1) (hv 1 0) (abs_nonneg _) (by norm_num)
      linarith
    exact_mod_cast h2
  let k : Key := (⟨qnorm v, abs_le.mp hn8⟩, fun i => ((v i : ℤ) : ZMod 2520))
  obtain ⟨hu0, hun, huc⟩ := hrep k v ⟨hv0, rfl, fun _ => rfl⟩
  set u := rep k with hu
  have hun' : qnorm u = qnorm v := hun
  have hQ : IsQuat ((qnorm u : ℝ)⁻¹ • (qconj u * quatMat (v 0) (v 1) (v 2) (v 3))) := by
    refine isQuat_of_congr (hun' ▸ hn0) (hun' ▸ hn8) fun i => ?_
    have := huc i
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp this
  have hn0' : (qnorm v : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hdet : ((qnorm u : ℝ)⁻¹ • (qconj u * quatMat (v 0) (v 1) (v 2) (v 3))).det = 1 := by
    rw [Matrix.det_smul, Matrix.det_mul, qconj_det, quatMat_int_det, hun', Fintype.card_fin]
    field_simp
  refine ⟨⟨_, hdet⟩, hQ, fun i j => ?_⟩
  have hBk : B k ≤ C := hC (Set.mem_range_self k)
  have hle : ∀ i j, |((qnorm u : ℝ)⁻¹ • qconj u) i j| ≤ C := by
    intro i j
    refine le_trans ?_ hBk
    calc _ ≤ ∑ j, |((qnorm u : ℝ)⁻¹ • qconj u) i j| :=
          Finset.single_le_sum (f := fun j => |((qnorm u : ℝ)⁻¹ • qconj u) i j|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, |((qnorm u : ℝ)⁻¹ • qconj u) i j|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hle 0 0)
  change |(((qnorm u : ℝ)⁻¹ • (qconj u * quatMat (v 0) (v 1) (v 2) (v 3))) * g.1) i j| ≤ _
  rw [← Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (hle _ _) (hv _ _) (abs_nonneg _) hC0)
    (mul_le_mul (hle _ _) (hv _ _) (abs_nonneg _) hC0)

/-- The orbit space is compact. -/
private theorem compactSpace_quotient : CompactSpace (MulAction.orbitRel.Quotient fuchs ℍ) := by
  obtain ⟨C, hC⟩ := exists_bdd_repr
  let S : Set SL(2, ℝ) := {g | ∀ i j, |g.1 i j| ≤ C}
  have hS : IsCompact S := by
    have h1 : IsCompact (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 =>
        Set.Icc (-C) C) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have h2 := Matrix.SpecialLinearGroup.isClosedEmbedding_val (R := ℝ) (n := Fin 2)
      |>.isCompact_preimage h1
    have h3 : S = (fun g : SL(2, ℝ) => g.1) ⁻¹' (Set.pi Set.univ fun _ : Fin 2 =>
        Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-C) C) := by
      ext g
      constructor
      · intro h i _ j _
        exact abs_le.mp (h i j)
      · intro h i j
        exact abs_le.mpr (h i trivial j trivial)
    rw [h3]
    exact h2
  have hK : IsCompact ((fun g : SL(2, ℝ) => g • UpperHalfPlane.I) '' S) :=
    hS.image isProperMap_smul_I.continuous
  have hK' := hK.image (continuous_quotient_mk' (s := MulAction.orbitRel fuchs ℍ))
  refine ⟨hK'.of_isClosed_subset isClosed_univ ?_⟩
  rintro q -
  induction q using Quotient.inductionOn' with
  | h τ =>
    obtain ⟨γ, hγ, hb⟩ := hC τ.toSL2R
    refine ⟨γ • τ, ⟨γ * τ.toSL2R, hb, ?_⟩, ?_⟩
    · change (γ * τ.toSL2R) • UpperHalfPlane.I = γ • τ
      rw [mul_smul, toSL2R_smul_I]
    · apply Quotient.sound
      exact ⟨⟨γ, hγ⟩, rfl⟩

end

/-! ### A metric that is hyperbolic in every preferred chart has curvature `-1` -/

section

open Bundle Manifold Set FiberBundle VectorField CovariantDerivative Filter
open scoped Manifold ContDiff Topology

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]

/-- A vector field on `M` as a section of the tangent bundle. -/
private abbrev secM (X : Π y : M, TangentSpace (𝓡 2) y) (z : M) :
    TotalSpace E2 (TangentSpace (𝓡 2) : M → Type) := ⟨z, X z⟩

/-- A vector field on the plane as a section of the tangent bundle. -/
private abbrev secE (X : Π y : E2, TangentSpace 𝓘(ℝ, E2) y) (z : E2) :
    TotalSpace E2 (TangentSpace 𝓘(ℝ, E2) : E2 → Type) := ⟨z, X z⟩

/-- The coordinate vector fields of the preferred chart at `x₀`. -/
private def frame (x₀ : M) (u : E2) (y : M) : TangentSpace (𝓡 2) y :=
  (trivializationAt E2 (TangentSpace (𝓡 2)) x₀).symmL ℝ y u

private theorem frame_add (x₀ : M) (u v : E2) (y : M) :
    frame x₀ (u + v) y = frame x₀ u y + frame x₀ v y :=
  map_add _ _ _

private theorem frame_smul (x₀ : M) (c : ℝ) (u : E2) (y : M) :
    frame x₀ (c • u) y = c • frame x₀ u y :=
  map_smul _ _ _

private theorem extend_eq_frame (x₀ : M) (u : TangentSpace (𝓡 2) x₀) {y : M}
    (hy : y ∈ (chartAt E2 x₀).source) : extend E2 u y = frame x₀ u y := by
  have h0 : (trivializationAt E2 (TangentSpace (𝓡 2)) x₀ ⟨x₀, u⟩).2 = u :=
    tangentCoordChange_self (I := 𝓡 2) (x := x₀) (z := x₀) (mem_extChartAt_source x₀)
  simp only [extend, frame]
  rw [h0]
  exact (Trivialization.symmL_apply (R := ℝ) _ (by simpa using hy) _).symm

/-- Extension of a tangent vector at `x₀`. -/
private def fld (x₀ : M) (u : E2) : Π y : M, TangentSpace (𝓡 2) y :=
  extend E2 (show TangentSpace (𝓡 2) x₀ from u)

private theorem fld_eq_frame (x₀ : M) (u : E2) {y : M}
    (hy : y ∈ (chartAt E2 x₀).source) : fld x₀ u y = frame x₀ u y := extend_eq_frame x₀ u hy

private theorem frame_self (x₀ : M) (u : E2) : frame x₀ u x₀ = u := by
  exact (extend_eq_frame x₀ u (mem_chart_source E2 x₀)).symm.trans
    (extend_apply_self E2 (E := TangentSpace (𝓡 2)) (show TangentSpace (𝓡 2) x₀ from u))

private theorem frame_surj (x₀ : M) {y : M} (hy : y ∈ (chartAt E2 x₀).source)
    (w : TangentSpace (𝓡 2) y) : ∃ c : E2, frame x₀ c y = w :=
  ⟨(trivializationAt E2 (TangentSpace (𝓡 2)) x₀).continuousLinearMapAt ℝ y w,
    Trivialization.symmL_continuousLinearMapAt _ (by simpa using hy) w⟩

private theorem mfderiv_chart_frame (x₀ : M) {y : M} (hy : y ∈ (chartAt E2 x₀).source) (u : E2) :
    mfderiv (𝓡 2) 𝓘(ℝ, E2) (extChartAt (𝓡 2) x₀) y (frame x₀ u y) = u := by
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy]
  exact Trivialization.continuousLinearMapAt_symmL _ (by simpa using hy) u

private theorem contMDiffAt_frame (x₀ : M) (u : E2) {y : M} (hy : y ∈ (chartAt E2 x₀).source) :
    ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E2)) ∞
      (fun z => (⟨z, frame x₀ u z⟩ : TotalSpace E2 (TangentSpace (𝓡 2) : M → Type))) y := by
  have hy' : y ∈ (trivializationAt E2 (TangentSpace (𝓡 2)) x₀).baseSet := by simpa using hy
  rw [Trivialization.contMDiffAt_section_iff _ hy']
  refine (contMDiffAt_const (c := u)).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E2 (TangentSpace (𝓡 2)) x₀).open_baseSet.mem_nhds hy'] with z hz
  have := Trivialization.continuousLinearMapAt_symmL (R := ℝ)
    (trivializationAt E2 (TangentSpace (𝓡 2)) x₀) hz u
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
    ite_eq_left hz] at this
  exact this

private theorem mdiffAt_frame (x₀ : M) (u : E2) {y : M} (hy : y ∈ (chartAt E2 x₀).source) :
    MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E2)) (secM (frame x₀ u)) y :=
  (contMDiffAt_frame x₀ u hy).mdifferentiableAt (by simp)

private theorem mlieBracket_frame (x₀ : M) (u v : E2) {y : M} (hy : y ∈ (chartAt E2 x₀).source) :
    mlieBracket (𝓡 2) (frame x₀ u) (frame x₀ v) y = 0 := by
  have : IsManifold (𝓡 2) (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  let c (u : E2) : Π x : E2, TangentSpace 𝓘(ℝ, E2) x := fun _ => u
  have hc (u : E2) (x : E2) :
      MDifferentiableAt 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) (secE (c u)) x := by
    have : ContMDiffAt 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 1 (secE (c u)) x := by
      rw [contMDiffAt_vectorSpace_iff_contDiffAt]
      exact contDiffAt_const
    exact this.mdifferentiableAt one_ne_zero
  have hpull (u : E2) : ∀ z ∈ (chartAt E2 x₀).source,
      mpullback (𝓡 2) 𝓘(ℝ, E2) (extChartAt (𝓡 2) x₀) (c u) z = frame x₀ u z := by
    intro z hz
    have hinv := isInvertible_mfderiv_extChartAt (I := 𝓡 2) (x := x₀) (y := z) (by simpa using hz)
    rw [mpullback_apply]
    obtain ⟨A, hA⟩ := hinv
    have h1 := mfderiv_chart_frame x₀ hz u
    rw [← hA] at h1 ⊢
    rw [ContinuousLinearMap.inverse_equiv]
    exact (A.symm_apply_eq).mpr h1.symm
  have hev (u : E2) : mpullback (𝓡 2) 𝓘(ℝ, E2) (extChartAt (𝓡 2) x₀) (c u) =ᶠ[𝓝 y] frame x₀ u := by
    filter_upwards [(chartAt E2 x₀).open_source.mem_nhds hy] with z hz using hpull u z hz
  rw [← mlieBracketWithin_univ, ← Filter.EventuallyEq.mlieBracketWithin_vectorField_eq_nhds
    (hev u) (hev v), mlieBracketWithin_univ, ← mpullback_mlieBracket (n := ∞) (hc u _) (hc v _)
    (contMDiffAt_extChartAt' hy) (by simp)]
  have h0 : mlieBracket 𝓘(ℝ, E2) (c u) (c v) (extChartAt (𝓡 2) x₀ y) = 0 := by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ]
    simp only [lieBracket]
    have h1 (u : E2) : fderiv ℝ (c u) (extChartAt (𝓡 2) x₀ y) = 0 :=
      fderiv_const_apply (𝕜 := ℝ) (F := E2) u
    rw [h1, h1]
    exact sub_self (0 : E2)
  rw [mpullback_apply, h0, map_zero]

/-- Second coordinate in the preferred chart. -/
private def ht (x₀ y : M) : ℝ := (chartAt E2 x₀ y) 1

private theorem mvfderiv_ht_comp (x₀ : M) {φ : ℝ → ℝ} {φ' : ℝ} {y : M}
    (hy : y ∈ (chartAt E2 x₀).source)
    (hφ : HasDerivAt φ φ' (ht x₀ y)) (w : E2) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (φ ∘ ht x₀) y ∧
      mvfderiv (𝓡 2) (φ ∘ ht x₀) y (frame x₀ w y) = φ' * w 1 := by
  have h1 : HasFDerivAt (fun p : E2 => p 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (extChartAt (𝓡 2) x₀ y) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have h2 : HasFDerivAt (φ ∘ fun p : E2 => p 1) (φ' • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (extChartAt (𝓡 2) x₀ y) := by
    refine HasDerivAt.comp_hasFDerivAt _ ?_ h1
    exact hφ
  have h3 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E2) (extChartAt (𝓡 2) x₀) y :=
    mdifferentiableAt_extChartAt hy
  have h4 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (φ ∘ fun p : E2 => p 1) (extChartAt (𝓡 2) x₀ y) :=
    h2.differentiableAt.mdifferentiableAt
  have heq : φ ∘ ht x₀ = (φ ∘ fun p : E2 => p 1) ∘ extChartAt (𝓡 2) x₀ := rfl
  rw [heq]
  refine ⟨h4.comp y h3, ?_⟩
  rw [mvfderiv_comp_apply y h4 h3, mfderiv_chart_frame x₀ hy]
  have h5 : mvfderiv 𝓘(ℝ, E2) (φ ∘ fun p : E2 => p 1) (extChartAt (𝓡 2) x₀ y) =
      fderiv ℝ (φ ∘ fun p : E2 => p 1) (extChartAt (𝓡 2) x₀ y) := by
    ext w
    simp only [mvfderiv, mfderiv_eq_fderiv]
    rfl
  rw [h5, h2.fderiv]
  rfl

/-- Christoffel term of the hyperbolic metric. -/
private def chr (a b : E2) : E2 := a 1 • b + b 1 • a - inner ℝ a b • EuclideanSpace.single 1 1

private theorem inner_chr (a b c : E2) :
    inner ℝ (chr a b) c = a 1 * inner ℝ b c + b 1 * inner ℝ a c - inner ℝ a b * c 1 := by
  simp [chr, inner_add_left, inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left]

section Metric

variable [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : M ↦ TangentSpace (𝓡 2) x)]

private instance instRiemOne : IsContMDiffRiemannianBundle (𝓡 2) 1 E2
    (fun x : M ↦ TangentSpace (𝓡 2) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- The metric is hyperbolic in the preferred chart at `x₀`. -/
private def HypAt (x₀ : M) : Prop :=
  ∀ y ∈ (chartAt E2 x₀).source, 0 < ht x₀ y ∧
    ∀ u v : E2, inner ℝ (frame x₀ u y) (frame x₀ v y) = inner ℝ u v / ht x₀ y ^ 2

omit [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : M ↦ TangentSpace (𝓡 2) x)] in
private theorem deriv_inner_frame {x₀ : M} (h : HypAt x₀) {y : M} (hy : y ∈ (chartAt E2 x₀).source)
    (a b c : E2) :
    mvfderiv (𝓡 2) (fun z => inner ℝ (frame x₀ a z) (frame x₀ b z)) y (frame x₀ c y) =
      inner ℝ a b * (-2 / ht x₀ y ^ 3) * c 1 := by
  have hpos := (h y hy).1
  have hφ : HasDerivAt (fun t : ℝ => inner ℝ a b / t ^ 2) (inner ℝ a b * (-2 / ht x₀ y ^ 3))
      (ht x₀ y) := by
    have h1 := (HasDerivAt.inv (hasDerivAt_pow 2 (ht x₀ y)) (by positivity)).const_mul
      (inner ℝ a b)
    refine h1.congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · push_cast
      field_simp
    · exact Eventually.of_forall fun t => by simp [div_eq_mul_inv]
  rw [← (mvfderiv_ht_comp x₀ hy hφ c).2]
  have hev : (fun z => inner ℝ (frame x₀ a z) (frame x₀ b z)) =ᶠ[𝓝 y]
      (fun t : ℝ => inner ℝ a b / t ^ 2) ∘ ht x₀ := by
    filter_upwards [(chartAt E2 x₀).open_source.mem_nhds hy] with z hz using (h z hz).2 a b
  have h1 := (mvfderiv_ht_comp x₀ hy hφ c).1.hasMFDerivAt.congr_of_eventuallyEq hev
  exact DFunLike.congr_fun h1.mfderiv (frame x₀ c y)

/-- The Levi-Civita connection on the coordinate frame. -/
private theorem lc_frame {x₀ : M} (h : HypAt x₀) {y : M} (hy : y ∈ (chartAt E2 x₀).source)
    (a b : E2) :
    leviCivitaConnection (𝓡 2) M (frame x₀ b) y (frame x₀ a y) =
      frame x₀ ((-(ht x₀ y)⁻¹) • chr a b) y := by
  have hpos := (h y hy).1
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  obtain ⟨c, hc⟩ := frame_surj x₀ hy (leviCivitaConnection (𝓡 2) M (frame x₀ b) y (frame x₀ a y) -
      frame x₀ ((-(ht x₀ y)⁻¹) • chr a b) y)
  nth_rw 2 [← hc]
  rw [inner_sub_left]
  have key := leviCivitaConnection_apply_inner (𝓡 2) (mdiffAt_frame x₀ a hy)
    (mdiffAt_frame x₀ b hy) (mdiffAt_frame x₀ c hy)
  beta_reduce at key
  rw [key, deriv_inner_frame h hy, deriv_inner_frame h hy, deriv_inner_frame h hy,
    mlieBracket_frame x₀ _ _ hy, mlieBracket_frame x₀ _ _ hy, mlieBracket_frame x₀ _ _ hy,
    (h y hy).2, inner_smul_left, inner_chr]
  simp only [inner_zero_right, real_inner_comm b a, real_inner_comm c a]
  simp
  field_simp
  ring

private theorem sectionalCurvature_eq {x₀ : M} (h : HypAt x₀) (u v : E2)
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (𝓡 2) x₀ (show TangentSpace (𝓡 2) x₀ from u)
      (show TangentSpace (𝓡 2) x₀ from v) = -1 := by
  have hx₀ := mem_chart_source E2 x₀
  have hpos := (h x₀ hx₀).1
  set p := ht x₀ x₀ with hp
  have hU : ∀ᶠ y in 𝓝 x₀, y ∈ (chartAt E2 x₀).source := (chartAt E2 x₀).open_source.mem_nhds hx₀
  have hgerm (w : E2) : ∀ᶠ y in 𝓝 x₀, fld x₀ w y = frame x₀ w y :=
    hU.mono fun y hy => fld_eq_frame x₀ w hy
  have hcov := (leviCivitaConnection (𝓡 2) M).isCovariantDerivativeOn (s := univ)
  -- first covariant derivatives near `x₀`
  have h1 (a : E2) : ∀ᶠ y in 𝓝 x₀,
      leviCivitaConnection (𝓡 2) M (fld x₀ v) y (fld x₀ a y) =
        ((fun t : ℝ => -t⁻¹) ∘ ht x₀) y • frame x₀ (chr a v) y := by
    filter_upwards [hU, (hgerm v).eventually_nhds] with y hy hgy
    have : leviCivitaConnection (𝓡 2) M (fld x₀ v) y =
        leviCivitaConnection (𝓡 2) M (frame x₀ v) y :=
      hcov.congr_of_eventuallyEq
        ((mdiffAt_frame x₀ v hy).congr_of_eventuallyEq
          (hgy.mono fun z hz => by simp only [hz])) (mdiffAt_frame x₀ v hy) univ_mem hgy
    rw [this, fld_eq_frame x₀ a hy, lc_frame h hy, frame_smul]
    rfl
  have hφ : HasDerivAt (fun t : ℝ => -t⁻¹) ((p ^ 2)⁻¹) (ht x₀ x₀) := by
    have := (hasDerivAt_inv hpos.ne').neg
    simpa using! this
  -- second covariant derivatives at `x₀`
  have h2 (a b : E2) :
      leviCivitaConnection (𝓡 2) M
        (fun y ↦ leviCivitaConnection (𝓡 2) M (fld x₀ v) y (fld x₀ a y)) x₀ b =
        frame x₀ ((p ^ 2)⁻¹ • (chr b (chr a v) + b 1 • chr a v)) x₀ := by
    have hd := mvfderiv_ht_comp x₀ hx₀ hφ b
    have hfr := mdiffAt_frame x₀ (chr a v) hx₀
    have hsm : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E2))
        (secM (((fun t : ℝ => -t⁻¹) ∘ ht x₀) • frame x₀ (chr a v))) x₀ :=
      hd.1.smul_section hfr
    rw [hcov.congr_of_eventuallyEq (hsm.congr_of_eventuallyEq
      ((h1 a).mono fun z hz => by simp only [hz]; rfl)) hsm univ_mem (h1 a),
      hcov.leibniz hfr hd.1]
    have hb : b = frame x₀ b x₀ := (frame_self x₀ b).symm
    have h3 := hd.2
    have h4 := lc_frame h hx₀ b (chr a v)
    rw [frame_self] at h3 h4
    change ((fun t : ℝ => -t⁻¹) ∘ ht x₀) x₀ •
      leviCivitaConnection (𝓡 2) M (frame x₀ (chr a v)) x₀ b +
      mvfderiv (𝓡 2) ((fun t : ℝ => -t⁻¹) ∘ ht x₀) x₀ b • frame x₀ (chr a v) x₀ = _
    rw [h4, h3, ← frame_smul, ← frame_smul, ← frame_add]
    congr 1
    simp only [Function.comp_apply, ← hp]
    module
  have hbr : mlieBracket (𝓡 2) (fld x₀ u) (fld x₀ v) x₀ = 0 := by
    rw [← mlieBracketWithin_univ, Filter.EventuallyEq.mlieBracketWithin_vectorField_eq_nhds
      (hgerm u) (hgerm v), mlieBracketWithin_univ]
    exact mlieBracket_frame x₀ _ _ hx₀
  have hR : riemannCurvature (𝓡 2) x₀ (show TangentSpace (𝓡 2) x₀ from u)
      (show TangentSpace (𝓡 2) x₀ from v) (show TangentSpace (𝓡 2) x₀ from v) =
      frame x₀ ((p ^ 2)⁻¹ •
      (chr u (chr v v) + u 1 • chr v v - chr v (chr u v) - v 1 • chr u v)) x₀ := by
    change leviCivitaConnection (𝓡 2) M
        (fun y ↦ leviCivitaConnection (𝓡 2) M (fld x₀ v) y (fld x₀ v y)) x₀ u -
      leviCivitaConnection (𝓡 2) M
        (fun y ↦ leviCivitaConnection (𝓡 2) M (fld x₀ v) y (fld x₀ u y)) x₀ v -
      leviCivitaConnection (𝓡 2) M (fld x₀ v) x₀ (mlieBracket (𝓡 2) (fld x₀ u) (fld x₀ v) x₀) = _
    rw [h2 v u, h2 u v, hbr, map_zero, sub_zero, sub_eq_add_neg, ← neg_one_smul ℝ (frame x₀ _ _),
      ← frame_smul, ← frame_add]
    congr 1
    module
  have hin (a b : E2) :
      inner ℝ (show TangentSpace (𝓡 2) x₀ from a) (show TangentSpace (𝓡 2) x₀ from b) =
        inner ℝ a b / p ^ 2 := by
    have := (h x₀ hx₀).2 a b
    rwa [frame_self, frame_self] at this
  have hR' := (h x₀ hx₀).2 ((p ^ 2)⁻¹ •
      (chr u (chr v v) + u 1 • chr v v - chr v (chr u v) - v 1 • chr u v)) u
  rw [← hR, frame_self] at hR'
  rw [sectionalCurvature, hR', ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hin u u, hin v v, hin u v]
  have hdet : (inner ℝ u u * inner ℝ v v
      - inner ℝ u v ^ 2 : ℝ) ≠ 0 := by
    intro h0
    have hli : LinearIndependent ℝ ![u, v] := huv
    rw [LinearIndependent.pair_iff] at hli
    simp only [PiLp.inner_apply, Fin.sum_univ_two] at h0
    simp only [Fin.isValue, inner_self_eq_norm_sq_to_K, Real.norm_eq_abs,
      RCLike.ofReal_real_eq_id, id_eq, sq_abs, RCLike.inner_apply, conj_trivial] at h0
    have h1 : u 0 * v 1 - u 1 * v 0 = 0 := by
      have : (u 0 * v 1 - u 1 * v 0) ^ 2 = 0 := by
        linear_combination h0
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have h2 := hli (v 1) (-u 1) (by
      ext i; fin_cases i
      · simp; linear_combination h1
      · simp; ring)
    have h3 := hli (v 0) (-u 0) (by
      ext i; fin_cases i
      · simp; ring
      · simp; linear_combination -h1)
    have h4 := hli 1 0 (by
      ext i; fin_cases i
      · simpa using h3.2
      · simpa using h2.2)
    exact one_ne_zero h4.1
  have hpp : p ^ 2 ≠ 0 := by positivity
  have key : (inner ℝ (chr u (chr v v) + u 1 • chr v v - chr v (chr u v) -
      v 1 • chr u v) u : ℝ) =
      -(inner ℝ u u * inner ℝ v v
      - inner ℝ u v ^ 2) := by
    simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_chr]
    simp only [chr, PiLp.inner_apply, Fin.sum_univ_two]
    simp
    ring
  rw [inner_smul_left]
  erw [key]
  simp only [conj_trivial, ← hp]
  field_simp

end Metric

end

/-! ### The closed hyperbolic surface -/

section

open Bundle Manifold Set Filter UpperHalfPlane Topology
open scoped Manifold ContDiff Topology MatrixGroups

/-- The isometry between the complex and the Euclidean plane. -/
private abbrev cE : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

/-- Coordinates of the upper half-plane. -/
private def upE (τ : ℍ) : E2 := cE (τ : ℂ)

private theorem upE_open : IsOpenEmbedding upE :=
  cE.toHomeomorph.isOpenEmbedding.comp isOpenEmbedding_coe

private instance upCharted : ChartedSpace E2 ℍ := upE_open.singletonChartedSpace

private instance upManifold : IsManifold (𝓡 2) ∞ ℍ := upE_open.isManifold_singleton

private theorem upChart_source (τ : ℍ) : (chartAt E2 τ).source = univ := rfl

private theorem contMDiff_upE : ContMDiff (𝓡 2) (𝓡 2) ∞ upE := contMDiff_isOpenEmbedding upE_open

private theorem contMDiff_smul_up (g : SL(2, ℝ)) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (fun τ : ℍ => g • τ) := by
  apply ContMDiff.of_comp_isOpenEmbedding upE_open
  intro τ
  have h1 : ContDiffAt ℝ ∞ (fun p : E2 => cE (UpperHalfPlane.num (g : GL (Fin 2) ℝ) (cE.symm p) /
      UpperHalfPlane.denom (g : GL (Fin 2) ℝ) (cE.symm p))) (upE τ) := by
    refine cE.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ ?_
    have hs : ContDiffAt ℝ ∞ (fun p : E2 => cE.symm p) (upE τ) :=
      cE.symm.toContinuousLinearEquiv.contDiff.contDiffAt
    unfold UpperHalfPlane.num UpperHalfPlane.denom
    simp only [div_eq_mul_inv]
    refine ((contDiffAt_const.mul hs).add contDiffAt_const).mul
      (((contDiffAt_const.mul hs).add contDiffAt_const).inv ?_)
    have := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) τ
    simpa [upE, UpperHalfPlane.denom] using this
  have h2 := h1.contMDiffAt.comp τ (contMDiff_upE τ)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun σ => ?_)
  simp only [Function.comp_apply, upE, LinearIsometryEquiv.symm_apply_apply]
  rw [← UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  rfl

/-- The closed hyperbolic surface. -/
private abbrev Surf : Type := MulAction.orbitRel.Quotient fuchs ℍ

private instance surf_manifold : IsManifold (𝓡 2) ∞ Surf :=
  MulAction.isManifold_quotient fun γ => contMDiff_smul_up γ.1

private instance surf_compact : CompactSpace Surf := compactSpace_quotient

private instance surf_connected : ConnectedSpace Surf :=
  inferInstanceAs (ConnectedSpace (Quotient (MulAction.orbitRel fuchs ℍ)))

/-- The projection. -/
private def prj (τ : ℍ) : Surf := Quotient.mk (MulAction.orbitRel fuchs ℍ) τ

private theorem prj_smul (γ : fuchs) (τ : ℍ) : prj (γ • τ) = prj τ := Quotient.sound ⟨γ, rfl⟩

private theorem prj_eq {τ σ : ℍ} (h : prj τ = prj σ) : ∃ γ : fuchs, γ • σ = τ := Quotient.exact h

/-- Charts of the surface are local sections of the projection. -/
private theorem chart_spec (q : Surf) : ∃ s : OpenPartialHomeomorph Surf ℍ,
    (∀ τ, s.symm τ = prj τ) ∧ chartAt E2 q = s ≫ₕ chartAt E2 UpperHalfPlane.I := by
  refine ⟨(isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := fuchs)
    (E := ℍ)).isCoveringMap.isLocalHomeomorph.localInverseAt
      (Quotient.mk_surjective.hasRightInverse.choose q), fun τ => ?_, rfl⟩
  rw [IsLocalHomeomorph.localInverseAt_symm]
  rfl

private theorem chart_source {q : Surf} {s : OpenPartialHomeomorph Surf ℍ}
    (hs : chartAt E2 q = s ≫ₕ chartAt E2 UpperHalfPlane.I) :
    (chartAt E2 q).source = s.source := by
  rw [hs, OpenPartialHomeomorph.trans_source, upChart_source, preimage_univ, inter_univ]

/-- The derivative of a deck transformation in coordinates. -/
private theorem hasFDerivAt_smul_up (g : SL(2, ℝ)) (τ : ℍ) (e : OpenPartialHomeomorph ℍ E2)
    (he : ∀ σ, e σ = upE σ) (hs : e.source = univ) :
    ∃ D : E2 →L[ℝ] E2, HasFDerivAt (fun p => upE (g • e.symm p)) D (upE τ) ∧
      ∀ a b : E2, inner ℝ (D a) (D b) / (g • τ).im ^ 2 = inner ℝ a b / τ.im ^ 2 := by
  set d : ℂ := UpperHalfPlane.denom (g : GL (Fin 2) ℝ) τ with hd
  have hd0 : d ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  have hdet : (0 : ℝ) < (g : GL (Fin 2) ℝ).val.det := by simp
  have h1 : HasDerivAt (fun z ↦ ↑((g : GL (Fin 2) ℝ) • ofComplex z) : ℂ → ℂ) (1 / d ^ 2) τ := by
    have := (UpperHalfPlane.hasStrictDerivAt_smul hdet τ).hasDerivAt
    simpa using this
  have h2 := h1.hasFDerivAt.restrictScalars ℝ
  have h3 := (cE.toContinuousLinearEquiv.hasFDerivAt
    (x := (((g : GL (Fin 2) ℝ) • (ofComplex (τ : ℂ) : ℍ) : ℍ) : ℂ))).comp (τ : ℂ) h2
  have h4 : HasFDerivAt (fun p : E2 => cE.symm p)
      (cE.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ) (upE τ) :=
    cE.symm.toContinuousLinearEquiv.hasFDerivAt
  have h5 : cE.symm (upE τ) = (τ : ℂ) := cE.symm_apply_apply _
  rw [← h5] at h3
  have h6 := h3.comp (upE τ) h4
  refine ⟨_, h6.congr_of_eventuallyEq ?_, ?_⟩
  · have hopen : range upE ∈ 𝓝 (upE τ) := upE_open.isOpen_range.mem_nhds ⟨τ, rfl⟩
    filter_upwards [hopen] with p hp
    obtain ⟨σ, rfl⟩ := hp
    have h7 : e.symm (upE σ) = σ := by
      rw [← he σ]; exact e.left_inv (by rw [hs]; trivial)
    rw [h7]
    simp only [Function.comp_apply, upE]
    change _ = cE (((g : GL (Fin 2) ℝ) • ofComplex (cE.symm (cE (σ : ℂ))) : ℍ) : ℂ)
    rw [LinearIsometryEquiv.symm_apply_apply, ofComplex_apply]
    rfl
  · intro a b
    have him : (g • τ).im = τ.im / Complex.normSq d := by
      have := UpperHalfPlane.im_smul_eq_div_normSq (g : GL (Fin 2) ℝ) τ
      rw [show g • τ = (g : GL (Fin 2) ℝ) • τ from rfl, this]
      simp [hd]
    have hn : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd0
    have h8 : ∀ a b : E2, inner ℝ (cE ((1 / d ^ 2) * cE.symm a)) (cE ((1 / d ^ 2) * cE.symm b)) =
        inner ℝ a b / Complex.normSq d ^ 2 := by
      intro a b
      rw [LinearIsometryEquiv.inner_map_map]
      have h9 : inner ℝ a b = inner ℝ (cE.symm a) (cE.symm b) :=
        (cE.symm.inner_map_map a b).symm
      have h11 : (1 / d ^ 2) * (starRingEnd ℂ) (1 / d ^ 2) =
          (((Complex.normSq d ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.mul_conj]
        simp
      have h10 : (1 / d ^ 2 * cE.symm b) * (starRingEnd ℂ) (1 / d ^ 2 * cE.symm a) =
          (((Complex.normSq d ^ 2)⁻¹ : ℝ) : ℂ) * (cE.symm b * (starRingEnd ℂ) (cE.symm a)) := by
        rw [← h11, map_mul]
        ring
      rw [h9, Complex.inner, Complex.inner, h10, Complex.re_ofReal_mul]
      field_simp
    have h12 : ∀ a : E2, _ = cE ((1 / d ^ 2) * cE.symm a) := fun a => by
      rw [mul_comm]
    rw [him]
    have h13 := h8 a b
    rw [← h12, ← h12] at h13
    refine (congrArg (· / (τ.im / Complex.normSq d) ^ 2) h13).trans ?_
    have := τ.im_pos
    field_simp

/-- Coordinates of a tangent vector in the chart at `q₀`. -/
private def crd (q₀ y : Surf) (a : TangentSpace (𝓡 2) y) : E2 :=
  (trivializationAt E2 (TangentSpace (𝓡 2)) q₀ ⟨y, a⟩).2

/-- The hyperbolic length is invariant under coordinate changes. -/
private theorem crd_inner {q₀ y : Surf} (hy : y ∈ (chartAt E2 q₀).source)
    (a b : TangentSpace (𝓡 2) y) :
    0 < ht q₀ y ∧ inner ℝ (crd q₀ y a) (crd q₀ y b) / ht q₀ y ^ 2 =
      inner ℝ (show E2 from a) (show E2 from b) / ht y y ^ 2 := by
  obtain ⟨s₀, hs₀, hc₀⟩ := chart_spec q₀
  obtain ⟨s₁, hs₁, hc₁⟩ := chart_spec y
  have hy₀ : y ∈ s₀.source := by rwa [chart_source hc₀] at hy
  have hy₁ : y ∈ s₁.source := by rw [← chart_source hc₁]; exact mem_chart_source E2 y
  have e0 : prj (s₀ y) = y := by rw [← hs₀, s₀.left_inv hy₀]
  have e1 : prj (s₁ y) = y := by rw [← hs₁, s₁.left_inv hy₁]
  obtain ⟨γ, hγ⟩ := prj_eq (e0.trans e1.symm)
  have hγ' : (γ : SL(2, ℝ)) • s₁ y = s₀ y := hγ
  have hh0 : ht q₀ y = (s₀ y).im := by rw [ht, hc₀]; rfl
  have hh1 : ht y y = (s₁ y).im := by rw [ht, hc₁]; rfl
  refine ⟨by rw [hh0]; exact (s₀ y).im_pos, ?_⟩
  obtain ⟨D, hD, hDi⟩ := hasFDerivAt_smul_up γ.1 (s₁ y) (chartAt E2 (UpperHalfPlane.I))
    (fun _ => rfl) rfl
  have hcrd : ∀ a : TangentSpace (𝓡 2) y, crd q₀ y a = D a := by
    intro a
    have h1 : crd q₀ y a = fderiv ℝ (chartAt E2 q₀ ∘ (chartAt E2 y).symm) (upE (s₁ y)) a := by
      rw [crd, TangentBundle.trivializationAt_apply]
      simp only [mfld_simps, fderivWithin_univ]
      rw [hc₁]
      rfl
    rw [h1]
    have h2 : (chartAt E2 q₀ ∘ (chartAt E2 y).symm) =ᶠ[𝓝 (upE (s₁ y))]
        fun p => upE (γ.1 • (chartAt E2 (UpperHalfPlane.I)).symm p) := by
      have h3 : ∀ᶠ σ in 𝓝 (s₁ y), γ.1 • σ ∈ s₀.target := by
        have hcont : Continuous fun σ : ℍ => γ.1 • σ := (contMDiff_smul_up γ.1).continuous
        exact hcont.continuousAt.preimage_mem_nhds
          (s₀.open_target.mem_nhds (by rw [hγ']; exact s₀.map_source hy₀))
      rw [← upE_open.map_nhds_eq, Filter.EventuallyEq, Filter.eventually_map]
      filter_upwards [h3] with σ hσ
      have h7 : (chartAt E2 (UpperHalfPlane.I)).symm (upE σ) = σ :=
        (chartAt E2 (UpperHalfPlane.I)).left_inv (x := σ) trivial
      rw [h7, Function.comp_apply, hc₁, hc₀]
      simp only [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans_symm,
        Function.comp_apply, h7, hs₁]
      rw [← prj_smul γ σ, ← hs₀]
      change upE (s₀ (s₀.symm (γ.1 • σ))) = _
      rw [s₀.right_inv hσ]
    rw [(hD.congr_of_eventuallyEq h2).fderiv]
  rw [hcrd, hcrd, hh0, hh1, ← hγ']
  exact hDi _ _

/-- The hyperbolic bilinear form. -/
private def hypForm (q : Surf) : LinearMap.BilinForm ℝ (TangentSpace (𝓡 2) q) :=
  (ht q q ^ 2)⁻¹ • (innerₗ E2 : LinearMap.BilinForm ℝ E2)

private theorem hypForm_apply (q : Surf) (a b : TangentSpace (𝓡 2) q) :
    hypForm q a b = inner ℝ (show E2 from a) (show E2 from b) / ht q q ^ 2 := by
  change (ht q q ^ 2)⁻¹ * inner ℝ (show E2 from a) (show E2 from b) = _
  rw [div_eq_inv_mul]

private theorem ht_self_pos (q : Surf) : 0 < ht q q :=
  (crd_inner (mem_chart_source E2 q) (0 : E2) (0 : E2)).1

private theorem contMDiffAt_ht (q₀ : Surf) : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ht q₀) q₀ := by
  have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, E2) ∞ (extChartAt (𝓡 2) q₀) q₀ := contMDiffAt_extChartAt
  have h2 : ContDiff ℝ ∞ (fun p : E2 => p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact h2.contMDiff.contMDiffAt.comp q₀ h1

/-- The hyperbolic metric on the surface. -/
private def hypMetric :
    ContMDiffRiemannianMetric (𝓡 2) ∞ E2 (fun x : Surf ↦ TangentSpace (𝓡 2) x) :=
  ContMDiffRiemannianMetric.ofContMDiffPairing (n := ⊤) hypForm
    (fun q a b => by rw [hypForm_apply, hypForm_apply, real_inner_comm])
    (fun q a ha => by
      rw [hypForm_apply]
      have h1 := ht_self_pos q
      have h2 : 0 < inner ℝ (show E2 from a) (show E2 from a) := real_inner_self_pos.mpr ha
      positivity)
    (fun X Y q₀ => by
      have hX := (contMDiffAt_section_iff q₀).mp (X.contMDiff q₀)
      have hY := (contMDiffAt_section_iff q₀).mp (Y.contMDiff q₀)
      have hpos := ht_self_pos q₀
      have h0 := (contDiff_inner (𝕜 := ℝ) (E := E2) (n := ∞)).contMDiff.contMDiffAt.comp q₀
        (hX.prodMk_space hY)
      have h1 := h0.div₀ ((contMDiffAt_ht q₀).pow 2) (by positivity)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(chartAt E2 q₀).open_source.mem_nhds (mem_chart_source E2 q₀)] with y hy
      rw [hypForm_apply]
      exact (crd_inner hy (X y) (Y y)).2.symm)

private theorem crd_frame {q₀ y : Surf} (hy : y ∈ (chartAt E2 q₀).source) (u : E2) :
    crd q₀ y (frame q₀ u y) = u := by
  have hy' : y ∈ (trivializationAt E2 (TangentSpace (𝓡 2)) q₀).baseSet := by simpa using hy
  have := Trivialization.continuousLinearMapAt_symmL (R := ℝ)
    (trivializationAt E2 (TangentSpace (𝓡 2)) q₀) hy' u
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
    ite_eq_left hy'] at this
  exact this

private theorem surf_hyperbolic : CarriesHyperbolicMetric Surf := by
  refine ⟨hypMetric, ?_⟩
  let instHyp : RiemannianBundle (fun x : Surf ↦ TangentSpace (𝓡 2) x) :=
    ⟨hypMetric.toRiemannianMetric⟩
  intro x u v huv
  refine sectionalCurvature_eq (x₀ := x) ?_ u v huv
  intro y hy
  refine ⟨(crd_inner hy (0 : E2) (0 : E2)).1, fun u v => ?_⟩
  have h1 : inner ℝ (frame x u y) (frame x v y) = hypForm y (frame x u y) (frame x v y) :=
    ContMDiffRiemannianMetric.ofContMDiffPairing_inner_apply _ _ _ _ _ _ _
  rw [h1, hypForm_apply, ← (crd_inner hy _ _).2, crd_frame hy, crd_frame hy]

end

/-! ### The Crofton integral -/

section

open Set Filter MeasureTheory Topology
open scoped ContDiff

/-- Cutoff `kap t = expNegInvGlue (1 - t)` (`0` for `t ≥ 1`; `(r, s) ↦ kap (r² + s²)` has
compact support). -/
private def kap (t : ℝ) : ℝ := expNegInvGlue (1 - t)

private theorem kap_nonneg (t : ℝ) : 0 ≤ kap t := expNegInvGlue.nonneg _

private theorem kap_zero {t : ℝ} (h : 1 ≤ t) : kap t = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

private theorem kap_pos {t : ℝ} (h : t < 1) : 0 < kap t := expNegInvGlue.pos_of_pos (by linarith)

private theorem kap_le_one (t : ℝ) : kap t ≤ 1 := by
  unfold kap expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  · rw [Real.exp_le_one_iff]
    have : 0 < 1 - t := by linarith [not_le.mp h]
    have := inv_pos.mpr this
    linarith

private theorem kap_contDiff : ContDiff ℝ ∞ kap :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The Crofton function `∫ κ(r² + s²) |a - s b| ds`. -/
private def crof (r a b : ℝ) : ℝ := ∫ s, kap (r ^ 2 + s ^ 2) * |a - s * b|

private theorem crof_support (r a b : ℝ) {A B : ℝ} (hA : A ≤ -1) (hB : 1 ≤ B) :
    Function.support (fun s => kap (r ^ 2 + s ^ 2) * |a - s * b|) ⊆ Ioc A B := by
  intro s hs
  have h1 : r ^ 2 + s ^ 2 < 1 := by
    by_contra h
    exact hs (by simp [kap_zero (not_lt.mp h)])
  constructor <;> nlinarith [sq_nonneg r]

private theorem crof_eq_interval (r a b : ℝ) {A B : ℝ} (hA : A ≤ -1) (hB : 1 ≤ B) :
    crof r a b = ∫ s in A..B, kap (r ^ 2 + s ^ 2) * |a - s * b| :=
  (intervalIntegral.integral_eq_integral_of_support_subset (crof_support r a b hA hB)).symm

private theorem crof_integrand_continuous (r a b : ℝ) :
    Continuous fun s => kap (r ^ 2 + s ^ 2) * |a - s * b| := by
  have := kap_contDiff.continuous
  fun_prop

private theorem crof_integrable (r a b : ℝ) :
    Integrable fun s => kap (r ^ 2 + s ^ 2) * |a - s * b| := by
  refine (crof_integrand_continuous r a b).integrable_of_hasCompactSupport ?_
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((crof_support r a b le_rfl le_rfl).trans Ioc_subset_Icc_self)

private theorem crof_nonneg (r a b : ℝ) : 0 ≤ crof r a b :=
  integral_nonneg fun _ => mul_nonneg (kap_nonneg _) (abs_nonneg _)

private theorem crof_zero {r : ℝ} (hr : 1 ≤ r ^ 2) (a b : ℝ) : crof r a b = 0 := by
  unfold crof
  rw [← integral_zero ℝ ℝ]
  congr 1
  funext s
  rw [kap_zero (by nlinarith [sq_nonneg s]), zero_mul]

private theorem crof_smul (r a b c : ℝ) : crof r (c * a) (c * b) = |c| * crof r a b := by
  unfold crof
  rw [← integral_const_mul]
  congr 1
  funext s
  rw [show c * a - s * (c * b) = c * (a - s * b) by ring, abs_mul]
  ring

private theorem crof_pos : 0 < crof 0 1 0 := by
  unfold crof
  rw [integral_pos_iff_support_of_nonneg (fun _ => mul_nonneg (kap_nonneg _) (abs_nonneg _))
    (crof_integrable 0 1 0)]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (0 : ℝ) 1) ?_)
  · simp
  · intro s hs
    have : kap (0 ^ 2 + s ^ 2) ≠ 0 := (kap_pos (by nlinarith [hs.1, hs.2])).ne'
    simp only [Function.mem_support, mul_zero, sub_zero, abs_one, mul_one]
    exact this

private theorem crof_le (r a b : ℝ) : crof r a b ≤ 2 * (|a| + |b|) := by
  rw [crof_eq_interval r a b le_rfl le_rfl]
  have h1 : ∫ s in (-1 : ℝ)..1, (|a| + |b|) = 2 * (|a| + |b|) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← h1]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((crof_integrand_continuous r a b).intervalIntegrable _ _) intervalIntegrable_const ?_
  intro s hs
  have h2 : |a - s * b| ≤ |a| + |b| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have : |s| ≤ 1 := abs_le.mpr hs
    nlinarith [abs_nonneg b, abs_nonneg s]
  calc _ ≤ 1 * |a - s * b| := by gcongr; exact kap_le_one _
    _ ≤ _ := by rw [one_mul]; exact h2

private theorem crof_continuous : Continuous fun p : ℝ × ℝ × ℝ => crof p.1 p.2.1 p.2.2 := by
  have h : (fun p : ℝ × ℝ × ℝ => crof p.1 p.2.1 p.2.2) = fun p : ℝ × ℝ × ℝ =>
      ∫ s in (-1 : ℝ)..1, kap (p.1 ^ 2 + s ^ 2) * |p.2.1 - s * p.2.2| :=
    funext fun p => crof_eq_interval _ _ _ le_rfl le_rfl
  rw [h]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have := kap_contDiff.continuous
  unfold Function.uncurry
  fun_prop

/-- Midpoint convexity along lines, in the form used for the Hessian. -/
private theorem crof_convex (r a b a' b' : ℝ) :
    2 * crof r a b ≤ crof r (a + a') (b + b') + crof r (a - a') (b - b') := by
  unfold crof
  rw [← integral_add (crof_integrable _ _ _) (crof_integrable _ _ _), ← integral_const_mul]
  refine integral_mono ((crof_integrable _ _ _).const_mul 2)
    ((crof_integrable _ _ _).add (crof_integrable _ _ _)) fun s => ?_
  have h1 : 2 * |a - s * b| ≤ |a + a' - s * (b + b')| + |a - a' - s * (b - b')| := by
    calc 2 * |a - s * b| = |(a + a' - s * (b + b')) + (a - a' - s * (b - b'))| := by
          rw [show (a + a' - s * (b + b')) + (a - a' - s * (b - b')) = 2 * (a - s * b) by ring,
            abs_mul, abs_two]
      _ ≤ _ := abs_add_le _ _
  have h2 := mul_le_mul_of_nonneg_left h1 (kap_nonneg (r ^ 2 + s ^ 2))
  simp only
  linarith

private theorem crof_flat {r a b : ℝ} (h : |b| < |a|) :
    crof r a b = SignType.sign a * ∫ s in (-1 : ℝ)..1, kap (r ^ 2 + s ^ 2) * (a - s * b) := by
  rw [crof_eq_interval r a b le_rfl le_rfl, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by norm_num)] at hs
  have hs' : |s| ≤ 1 := abs_le.mpr hs
  have h1 : |s * b| < |a| := by
    rw [abs_mul]; nlinarith [abs_nonneg b, abs_nonneg s]
  have h2 : |a - s * b| = SignType.sign a * (a - s * b) := by
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [abs_of_neg ha] at h1
      have := (abs_lt.mp h1)
      rw [sign_neg ha, abs_of_neg (by linarith)]
      simp
    · exact absurd h (by rw [abs_zero]; exact not_lt.mpr (abs_nonneg b))
    · rw [abs_of_pos ha] at h1
      have := (abs_lt.mp h1)
      rw [sign_pos ha, abs_of_pos (by linarith)]
      simp
  simp only
  rw [h2]; ring

private theorem crof_steep {r a b R : ℝ} (hb : b ≠ 0) (h : |a / b| < R) :
    crof r a b = |b| * ∫ t in (0 : ℝ)..(R + 1),
      t * (kap (r ^ 2 + (a / b + t) ^ 2) + kap (r ^ 2 + (a / b - t) ^ 2)) := by
  set m := a / b with hm
  have ham : a = b * m := by rw [hm]; field_simp
  have hm' := abs_lt.mp h
  have hR : 0 < R := (abs_nonneg _).trans_lt h
  have hc := kap_contDiff.continuous
  have h1 : crof r a b = |b| * crof r m 1 := by
    rw [← crof_smul, ham, mul_one]
  rw [h1, crof_eq_interval r m 1 (A := m - (R + 1)) (B := m + (R + 1)) (by linarith) (by linarith)]
  congr 1
  have h2 := intervalIntegral.integral_comp_add_left (a := -(R + 1)) (b := R + 1)
    (fun s => kap (r ^ 2 + s ^ 2) * |m - s * 1|) m
  rw [← sub_eq_add_neg] at h2
  rw [← h2]
  have hcont : Continuous fun t : ℝ => kap (r ^ 2 + (m + t) ^ 2) * |m - (m + t) * 1| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h3 := intervalIntegral.integral_comp_neg (a := 0) (b := R + 1)
    (fun t : ℝ => kap (r ^ 2 + (m + t) ^ 2) * |m - (m + t) * 1|)
  rw [neg_zero] at h3
  have hcont' : Continuous fun t : ℝ => kap (r ^ 2 + (m + -t) ^ 2) * |m - (m + -t) * 1| := by
    fun_prop
  rw [← h3, ← intervalIntegral.integral_add
    (hcont'.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by linarith)] at ht
  have e1 : |m - (m + -t) * 1| = t := by
    rw [show m - (m + -t) * 1 = t by ring, abs_of_nonneg ht.1]
  have e2 : |m - (m + t) * 1| = t := by
    rw [show m - (m + t) * 1 = -t by ring, abs_neg, abs_of_nonneg ht.1]
  simp only
  rw [e1, e2, ← sub_eq_add_neg]
  ring

/-- The Crofton function is smooth away from the zero vector. -/
private theorem crof_contDiffAt {r a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => crof p.1 p.2.1 p.2.2) (r, a, b) := by
  have hk := kap_contDiff
  by_cases hb : b = 0
  · have ha : a ≠ 0 := h.resolve_right (not_not.mpr hb)
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        ∫ s in (-1 : ℝ)..1, kap (p.1 ^ 2 + s ^ 2) * (p.2.1 - s * p.2.2) := by
      refine ContDiff.parametric_intervalIntegral (n := ⊤)
        (f := fun q : (ℝ × ℝ × ℝ) × ℝ => kap (q.1.1 ^ 2 + q.2 ^ 2) * (q.1.2.1 - q.2 * q.1.2.2)) ?_
      fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => ((SignType.sign a : ℝ)) *
        ∫ s in (-1 : ℝ)..1, kap (p.1 ^ 2 + s ^ 2) * (p.2.1 - s * p.2.2)) (r, a, b) :=
      contDiffAt_const.mul h1.contDiffAt
    refine h2.congr_of_eventuallyEq ?_
    have e1 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (r, a, b), |p.2.2| < |p.2.1| :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp [hb, ha])
    have e2 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (r, a, b), 0 < a * p.2.1 :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds
        (by simp only [mem_ofPred_eq]; exact mul_self_pos.mpr ha)
    filter_upwards [e1, e2] with p hp1 hp2
    rw [crof_flat hp1]
    congr 2
    rcases lt_or_gt_of_ne ha with ha | ha
    · rw [sign_neg ha, sign_neg (by nlinarith)]
    · rw [sign_pos ha, sign_pos (by nlinarith)]
  · set R := |a / b| + 1 with hR
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..(R + 1),
        t * (kap (p.1 ^ 2 + (p.2 + t) ^ 2) + kap (p.1 ^ 2 + (p.2 - t) ^ 2)) := by
      refine ContDiff.parametric_intervalIntegral (n := ⊤)
        (f := fun q : (ℝ × ℝ) × ℝ => q.2 * (kap (q.1.1 ^ 2 + (q.1.2 + q.2) ^ 2) +
          kap (q.1.1 ^ 2 + (q.1.2 - q.2) ^ 2))) ?_
      fun_prop
    have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 / p.2.2)) (r, a, b) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.fst.div contDiffAt_snd.snd hb)
    have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => |p.2.2|) (r, a, b) :=
      (contDiffAt_abs hb).comp (r, a, b) contDiffAt_snd.snd
    have h2 := h4.mul (h1.contDiffAt.comp (r, a, b) h3)
    refine h2.congr_of_eventuallyEq ?_
    have e1 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (r, a, b), p.2.2 ≠ 0 :=
      (isOpen_ne_fun (by fun_prop) (by fun_prop)).mem_nhds hb
    have e2 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (r, a, b), |p.2.1 / p.2.2| < R := by
      have hc : ContinuousAt (fun p : ℝ × ℝ × ℝ => |p.2.1 / p.2.2|) (r, a, b) :=
        ((contDiffAt_snd.fst.div contDiffAt_snd.snd hb :
          ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1 / p.2.2) (r, a, b)).continuousAt).abs
      exact hc.eventually_lt_const (by simp [hR])
    filter_upwards [e1, e2] with p hp1 hp2
    rw [crof_steep hp1 hp2]
    rfl

end

/-! ### Gnomonic coordinates and calibrations in the plane -/

section

open Set Filter MeasureTheory Topology
open scoped ContDiff

/-- The round norm in gnomonic coordinates. -/
private def rndA (X Y V W : ℝ) : ℝ := √(V ^ 2 + W ^ 2 + (X * W - Y * V) ^ 2) / (1 + X ^ 2 + Y ^ 2)

/-- The Crofton seminorm in gnomonic coordinates. -/
private def crofA (X Y V W : ℝ) : ℝ := ∫ s, kap ((Y - s * X) ^ 2 + s ^ 2) * |W - s * V|

/-- The round norm in stereographic coordinates. -/
private def rndS (α β α' β' : ℝ) : ℝ := 2 * √(α' ^ 2 + β' ^ 2) / (1 + (α ^ 2 + β ^ 2))

/-- The Crofton seminorm in stereographic coordinates. -/
private def crofS (α β α' β' : ℝ) : ℝ :=
  crof ((α ^ 2 + β ^ 2 - 1) / (2 * √(α ^ 2 + β ^ 2)))
    ((α ^ 2 + β ^ 2 + 1) * (α * α' + β * β') / (2 * ((α ^ 2 + β ^ 2) * √(α ^ 2 + β ^ 2))))
    ((α * β' - β * α') / (α ^ 2 + β ^ 2))

/-- First component of the derivative of the gnomonic coordinates. -/
private def dX (α β α' β' : ℝ) : ℝ := (β' * α - β * α') / α ^ 2

/-- Second component of the derivative of the gnomonic coordinates. -/
private def dY (α β α' β' : ℝ) : ℝ :=
  (2 * (α * α' + β * β') * (2 * α) - (α ^ 2 + β ^ 2 - 1) * (2 * α')) / (2 * α) ^ 2

private theorem rnd_transfer {α : ℝ} (hα : 0 < α) (β α' β' : ℝ) :
    rndA (β / α) ((α ^ 2 + β ^ 2 - 1) / (2 * α)) (dX α β α' β') (dY α β α' β') =
      rndS α β α' β' := by
  have h1 : 1 + (β / α) ^ 2 + ((α ^ 2 + β ^ 2 - 1) / (2 * α)) ^ 2 =
      (1 + (α ^ 2 + β ^ 2)) ^ 2 / (2 * α) ^ 2 := by
    field_simp; ring
  have h2 : dX α β α' β' ^ 2 + dY α β α' β' ^ 2 +
      (β / α * dY α β α' β' - (α ^ 2 + β ^ 2 - 1) / (2 * α) * dX α β α' β') ^ 2 =
      (α' ^ 2 + β' ^ 2) * ((1 + (α ^ 2 + β ^ 2)) / (2 * α ^ 2)) ^ 2 := by
    unfold dX dY; field_simp; ring
  rw [rndA, rndS, h1, h2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp

private theorem crof_transfer {α : ℝ} (hα : 0 < α) (β α' β' : ℝ) :
    crofA (β / α) ((α ^ 2 + β ^ 2 - 1) / (2 * α)) (dX α β α' β') (dY α β α' β') =
      crofS α β α' β' := by
  set ρ := √(α ^ 2 + β ^ 2) with hρ
  have hq : 0 < α ^ 2 + β ^ 2 := by positivity
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hq
  have hρ2 : ρ ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt hq.le
  set r := (α ^ 2 + β ^ 2 - 1) / (2 * ρ) with hr
  have hp : 0 < α / ρ := by positivity
  have h1 := Measure.integral_comp_mul_left (fun s => kap ((((α ^ 2 + β ^ 2 - 1) / (2 * α)) -
    (r * (β / ρ) + s) * (β / α)) ^ 2 + (r * (β / ρ) + s) ^ 2) *
    |dY α β α' β' - (r * (β / ρ) + s) * dX α β α' β'|) (α / ρ)
  have h2 := integral_add_left_eq_self (μ := volume) (fun s =>
    kap ((((α ^ 2 + β ^ 2 - 1) / (2 * α)) - s * (β / α)) ^ 2 + s ^ 2) *
      |dY α β α' β' - s * dX α β α' β'|) (r * (β / ρ))
  rw [crofA, ← h2]
  rw [abs_of_pos (inv_pos.mpr hp), smul_eq_mul] at h1
  have h3 : ∀ I J : ℝ, J = (α / ρ)⁻¹ * I → I = (α / ρ) * J := by
    intro I J h; rw [h]; field_simp
  rw [h3 _ _ h1, crofS, crof, ← hρ, ← hr, ← integral_const_mul]
  congr 1
  funext s
  have e1 : ((α ^ 2 + β ^ 2 - 1) / (2 * α) - (r * (β / ρ) + α / ρ * s) * (β / α)) ^ 2 +
      (r * (β / ρ) + α / ρ * s) ^ 2 = r ^ 2 + s ^ 2 := by
    have e2 : (α ^ 2 + β ^ 2 - 1) / (2 * α) = r * ρ / α := by rw [hr]; field_simp
    rw [e2]
    have hβ : β ^ 2 = ρ ^ 2 - α ^ 2 := by rw [hρ2]; ring
    field_simp
    have hβ4 : β ^ 4 = (ρ ^ 2 - α ^ 2) ^ 2 := by rw [← hβ]; ring
    have hβ3 : β ^ 3 = β * (ρ ^ 2 - α ^ 2) := by rw [← hβ]; ring
    ring_nf
    simp only [hβ4, hβ3, hβ]
    ring
  have e3 : α / ρ * |dY α β α' β' - (r * (β / ρ) + α / ρ * s) * dX α β α' β'| =
      |(α ^ 2 + β ^ 2 + 1) * (α * α' + β * β') / (2 * ((α ^ 2 + β ^ 2) * ρ)) -
        s * ((α * β' - β * α') / (α ^ 2 + β ^ 2))| := by
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
    congr 1
    rw [← hρ2]
    have hr' : r = (ρ ^ 2 - 1) / (2 * ρ) := by rw [hr, hρ2]
    rw [hr']
    unfold dX dY
    rw [← hρ2]
    have hβ : β ^ 2 = ρ ^ 2 - α ^ 2 := by rw [hρ2]; ring
    field_simp
    ring_nf
    simp only [hβ]
    ring
  rw [e1]
  linear_combination kap (r ^ 2 + s ^ 2) * e3

/-- The angular calibration of the round metric in the direction `(A, B)`. -/
private def calR (A B X Y : ℝ) : ℝ :=
  Real.arctan ((X * A + Y * B) / √(A ^ 2 + B ^ 2 + (X * B - Y * A) ^ 2))

/-- The form entering the derivative of the angular calibration. -/
private def dcalR (A B X Y V W : ℝ) : ℝ :=
  (A * V + B * W + (X * B - Y * A) * (X * W - Y * V)) /
    (√(A ^ 2 + B ^ 2 + (X * B - Y * A) ^ 2) * (1 + X ^ 2 + Y ^ 2))

private theorem calR_hasDerivAt {A B : ℝ} (h : A ≠ 0 ∨ B ≠ 0) {f g : ℝ → ℝ} {V W t : ℝ}
    (hf : HasDerivAt f V t) (hg : HasDerivAt g W t) :
    HasDerivAt (fun t => calR A B (f t) (g t)) (dcalR A B (f t) (g t) V W) t := by
  have hAB : 0 < A ^ 2 + B ^ 2 := by
    rcases h with h | h <;> positivity
  have hD : 0 < A ^ 2 + B ^ 2 + (f t * B - g t * A) ^ 2 := by positivity
  have h1 : HasDerivAt (fun t => A ^ 2 + B ^ 2 + (f t * B - g t * A) ^ 2)
      (2 * (f t * B - g t * A) * (V * B - W * A)) t := by
    have := (((hf.mul_const B).sub (hg.mul_const A)).pow 2).const_add (A ^ 2 + B ^ 2)
    refine this.congr_deriv ?_
    simp
  have h2 := h1.sqrt hD.ne'
  have h3 := (hf.mul_const A).add (hg.mul_const B)
  have hs : √(A ^ 2 + B ^ 2 + (f t * B - g t * A) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have h4 := (h3.div h2 hs).arctan
  refine h4.congr_deriv ?_
  have hs2 := Real.sq_sqrt hD.le
  simp only [Pi.add_apply, Pi.div_apply]
  rw [dcalR]
  set q := √(A ^ 2 + B ^ 2 + (f t * B - g t * A) ^ 2) with hq
  have hT : 0 < 1 + f t ^ 2 + g t ^ 2 := by positivity
  have h5 : q ^ 2 + (f t * A + g t * B) ^ 2 = (A ^ 2 + B ^ 2) * (1 + f t ^ 2 + g t ^ 2) := by
    rw [hs2]; ring
  have h6 : 1 + ((f t * A + g t * B) / q) ^ 2 =
      (A ^ 2 + B ^ 2) * (1 + f t ^ 2 + g t ^ 2) / q ^ 2 := by
    rw [← h5]; field_simp
  rw [h6]
  field_simp
  rw [hs2]
  ring

private theorem dcalR_le {A B : ℝ} (h : A ≠ 0 ∨ B ≠ 0) (X Y V W : ℝ) :
    dcalR A B X Y V W ≤ rndA X Y V W := by
  have hAB : 0 < A ^ 2 + B ^ 2 := by
    rcases h with h | h <;> positivity
  have hD : 0 < A ^ 2 + B ^ 2 + (X * B - Y * A) ^ 2 := by positivity
  rw [dcalR, rndA, ← div_div]
  gcongr
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hD), ← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (A * W - B * V), sq_nonneg (A * (X * W - Y * V) - (X * B - Y * A) * V),
    sq_nonneg (B * (X * W - Y * V) - (X * B - Y * A) * W)]

private theorem dcalR_self {A B : ℝ} (h : A ≠ 0 ∨ B ≠ 0) (X Y : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    dcalR A B X Y (c * A) (c * B) = rndA X Y (c * A) (c * B) := by
  have hAB : 0 < A ^ 2 + B ^ 2 := by
    rcases h with h | h <;> positivity
  have hD : 0 < A ^ 2 + B ^ 2 + (X * B - Y * A) ^ 2 := by positivity
  have h1 : (c * A) ^ 2 + (c * B) ^ 2 + (X * (c * B) - Y * (c * A)) ^ 2 =
      c ^ 2 * (A ^ 2 + B ^ 2 + (X * B - Y * A) ^ 2) := by ring
  have h2 : A * (c * A) + B * (c * B) + (X * B - Y * A) * (X * (c * B) - Y * (c * A)) =
      c * √(A ^ 2 + B ^ 2 + (X * B - Y * A) ^ 2) ^ 2 := by
    rw [Real.sq_sqrt hD.le]; ring
  rw [dcalR, rndA, h1, h2, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have := Real.sqrt_pos.mpr hD
  field_simp

private theorem dcalR_lt {A B : ℝ} (h : A ≠ 0 ∨ B ≠ 0) (X Y : ℝ) {V W : ℝ}
    (hVW : ¬ ∃ c : ℝ, 0 ≤ c ∧ V = c * A ∧ W = c * B) : dcalR A B X Y V W < rndA X Y V W := by
  have hAB : 0 < A ^ 2 + B ^ 2 := by
    rcases h with h | h <;> positivity
  have hD : 0 < A ^ 2 + B ^ 2 + (X * B - Y * A) ^ 2 := by positivity
  rw [dcalR, rndA, ← div_div]
  gcongr
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr hD), ← Real.sqrt_mul (by positivity)]
  by_cases h0 : A * W - B * V = 0
  · -- parallel, opposite direction
    set c := (A * V + B * W) / (A ^ 2 + B ^ 2) with hc
    have hV : V = c * A := by rw [hc]; field_simp; linear_combination (-B) * h0
    have hW : W = c * B := by rw [hc]; field_simp; linear_combination A * h0
    have hc0 : c < 0 := by
      by_contra hcon
      exact hVW ⟨c, not_lt.mp hcon, hV, hW⟩
    refine lt_of_lt_of_le ?_ (Real.sqrt_nonneg _)
    rw [hV, hW]
    have : A * (c * A) + B * (c * B) + (X * B - Y * A) * (X * (c * B) - Y * (c * A)) =
      c * (A ^ 2 + B ^ 2 + (X * B - Y * A) ^ 2) := by ring
    rw [this]
    exact mul_neg_of_neg_of_pos hc0 hD
  · apply Real.lt_sqrt_of_sq_lt
    have := lt_of_le_of_ne (sq_nonneg (A * W - B * V)) (Ne.symm (pow_ne_zero 2 h0))
    nlinarith [sq_nonneg (A * (X * W - Y * V) - (X * B - Y * A) * V),
      sq_nonneg (B * (X * W - Y * V) - (X * B - Y * A) * W)]

/-- Primitive of the density along the offset. -/
private def Kp (s w : ℝ) : ℝ := ∫ q in (0 : ℝ)..w, kap (q ^ 2 + s ^ 2)

private theorem Kp_hasDerivAt (s w : ℝ) : HasDerivAt (Kp s) (kap (w ^ 2 + s ^ 2)) w := by
  have hc : Continuous fun q : ℝ => kap (q ^ 2 + s ^ 2) := by
    have := kap_contDiff.continuous
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem Kp_continuous (X Y : ℝ) : Continuous fun s : ℝ => Kp s (Y - s * X) := by
  unfold Kp
  have := kap_contDiff.continuous
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (by fun_prop)
  fun_prop

/-- The sign with which a line crosses the direction `(A, B)`. -/
private def sgnC (A B s : ℝ) : ℝ := ((SignType.sign (B - s * A) : SignType) : ℝ)

private theorem sgnC_measurable (A B : ℝ) : Measurable (sgnC A B) := by
  unfold sgnC
  have : (fun s : ℝ => ((SignType.sign (B - s * A) : SignType) : ℝ)) =
      fun s => if 0 < B - s * A then 1 else if B - s * A < 0 then -1 else 0 := by
    funext s
    rw [sign_apply]
    split_ifs <;> simp
  rw [this]
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const)
  · exact measurableSet_lt measurable_const (by fun_prop)
  · exact measurableSet_lt (by fun_prop) measurable_const

private theorem sgnC_abs_le (A B s : ℝ) : |sgnC A B s| ≤ 1 := by
  unfold sgnC
  rcases lt_trichotomy (B - s * A) 0 with h | h | h
  · simp [sign_neg h]
  · simp [h]
  · simp [sign_pos h]

/-- The Crofton calibration in the direction `(A, B)`. -/
private def calC (A B X Y : ℝ) : ℝ := ∫ s in (-1 : ℝ)..1, sgnC A B s * Kp s (Y - s * X)

/-- The derivative of the Crofton calibration. -/
private def dcalC (A B X Y V W : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..1, sgnC A B s * (kap ((Y - s * X) ^ 2 + s ^ 2) * (W - s * V))

private theorem calC_hasFDerivAt (A B : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => calC A B p.1 p.2)
      (∫ s in (-1 : ℝ)..1, (sgnC A B s * kap ((p.2 - s * p.1) ^ 2 + s ^ 2)) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ - s • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
  have hk := kap_contDiff.continuous
  have hm := sgnC_measurable A B
  unfold calC
  refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun (p : ℝ × ℝ) (s : ℝ) => sgnC A B s * Kp s (p.2 - s * p.1))
    (F' := fun (p : ℝ × ℝ) (s : ℝ) => (sgnC A B s * kap ((p.2 - s * p.1) ^ 2 + s ^ 2)) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ - s • ContinuousLinearMap.fst ℝ ℝ ℝ))
    (bound := fun _ => 2) (s := univ) univ_mem ?_ ?_ ?_ ?_ intervalIntegrable_const ?_)
  · exact Eventually.of_forall fun q =>
      (hm.aestronglyMeasurable.mul (Kp_continuous q.1 q.2).aestronglyMeasurable)
  · refine (((Kp_continuous p.1 p.2).norm).intervalIntegrable (μ := volume) (-1) 1).mono_fun
      (hm.aestronglyMeasurable.mul (Kp_continuous p.1 p.2).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun s => ?_
    simp only [norm_mul, norm_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (sgnC_abs_le A B s)
  · exact (hm.aestronglyMeasurable.mul (by fun_prop :
      Continuous fun s : ℝ => kap ((p.2 - s * p.1) ^ 2 + s ^ 2)).aestronglyMeasurable).smul
      (by fun_prop : Continuous fun s : ℝ => (ContinuousLinearMap.snd ℝ ℝ ℝ -
        s • ContinuousLinearMap.fst ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ)).aestronglyMeasurable
  · refine Eventually.of_forall fun s hs q _ => ?_
    rw [uIoc_of_le (by norm_num)] at hs
    have hs' : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2⟩
    have h1 : ‖(ContinuousLinearMap.snd ℝ ℝ ℝ - s • ContinuousLinearMap.fst ℝ ℝ ℝ :
        ℝ × ℝ →L[ℝ] ℝ)‖ ≤ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun q => ?_
      have h2 : |q.2| ≤ ‖q‖ := norm_snd_le q
      have h3 : |q.1| ≤ ‖q‖ := norm_fst_le q
      have h5 : |q.2 - s * q.1| ≤ |q.2| + |s| * |q.1| := by
        rw [← abs_mul]; exact abs_sub _ _
      have h6 : |s| * |q.1| ≤ 1 * ‖q‖ := by gcongr
      calc _ = |q.2 - s * q.1| := by simp
        _ ≤ _ := by linarith
    rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (kap_nonneg _)]
    have h4 : |sgnC A B s| * kap ((q.2 - s * q.1) ^ 2 + s ^ 2) ≤ 1 :=
      (mul_le_of_le_one_left (kap_nonneg _) (sgnC_abs_le A B s)).trans (kap_le_one _)
    nlinarith [norm_nonneg (ContinuousLinearMap.snd ℝ ℝ ℝ - s • ContinuousLinearMap.fst ℝ ℝ ℝ :
        ℝ × ℝ →L[ℝ] ℝ), mul_nonneg (abs_nonneg (sgnC A B s))
          (kap_nonneg ((q.2 - s * q.1) ^ 2 + s ^ 2))]
  · refine Eventually.of_forall fun s _ q _ => ?_
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.2 - s * q.1)
        (ContinuousLinearMap.snd ℝ ℝ ℝ - s • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ - s • ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h2 := ((Kp_hasDerivAt s (q.2 - s * q.1)).comp_hasFDerivAt q h1).const_mul (sgnC A B s)
    rw [smul_smul] at h2
    exact h2

private theorem calC_hasDerivAt (A B : ℝ) {f g : ℝ → ℝ} {V W t : ℝ}
    (hf : HasDerivAt f V t) (hg : HasDerivAt g W t) :
    HasDerivAt (fun t => calC A B (f t) (g t)) (dcalC A B (f t) (g t) V W) t := by
  have h1 := HasFDerivAt.comp_hasDerivAt (f := fun t => (f t, g t)) t
    (calC_hasFDerivAt A B (f t, g t)) (HasDerivAt.prodMk hf hg)
  refine h1.congr_deriv ?_
  have hk := kap_contDiff.continuous
  have hm := sgnC_measurable A B
  rw [ContinuousLinearMap.intervalIntegral_apply]
  · rw [dcalC]
    apply intervalIntegral.integral_congr
    intro s _
    simp
    ring
  · refine ((by fun_prop : Continuous fun s : ℝ => kap ((g t - s * f t) ^ 2 + s ^ 2) •
      (ContinuousLinearMap.snd ℝ ℝ ℝ - s • ContinuousLinearMap.fst ℝ ℝ ℝ :
        ℝ × ℝ →L[ℝ] ℝ)).norm.intervalIntegrable (μ := volume) (-1) 1).mono_fun ?_ ?_
    · exact (hm.aestronglyMeasurable.mul (by fun_prop :
        Continuous fun s : ℝ => kap ((g t - s * f t) ^ 2 + s ^ 2)).aestronglyMeasurable).smul
        (by fun_prop : Continuous fun s : ℝ => (ContinuousLinearMap.snd ℝ ℝ ℝ -
          s • ContinuousLinearMap.fst ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ)).aestronglyMeasurable
    · refine Eventually.of_forall fun s => ?_
      simp only [norm_smul, norm_mul, norm_norm]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (sgnC_abs_le A B s)

private theorem crofA_eq_interval (X Y V W : ℝ) :
    crofA X Y V W = ∫ s in (-1 : ℝ)..1, kap ((Y - s * X) ^ 2 + s ^ 2) * |W - s * V| := by
  refine (intervalIntegral.integral_eq_integral_of_support_subset ?_).symm
  intro s hs
  have h1 : (Y - s * X) ^ 2 + s ^ 2 < 1 := by
    by_contra h
    exact hs (by simp [kap_zero (not_lt.mp h)])
  constructor <;> nlinarith [sq_nonneg (Y - s * X)]

private theorem crofA_integrand_continuous (X Y V W : ℝ) :
    Continuous fun s => kap ((Y - s * X) ^ 2 + s ^ 2) * |W - s * V| := by
  have := kap_contDiff.continuous
  fun_prop

private theorem dcalC_le (A B X Y V W : ℝ) : dcalC A B X Y V W ≤ crofA X Y V W := by
  have hk := kap_contDiff.continuous
  rw [crofA_eq_interval, dcalC]
  have hle : ∀ s, |sgnC A B s * (kap ((Y - s * X) ^ 2 + s ^ 2) * (W - s * V))| ≤
      kap ((Y - s * X) ^ 2 + s ^ 2) * |W - s * V| := by
    intro s
    rw [abs_mul, abs_mul, abs_of_nonneg (kap_nonneg _)]
    exact mul_le_of_le_one_left (mul_nonneg (kap_nonneg _) (abs_nonneg _)) (sgnC_abs_le A B s)
  have hi := (crofA_integrand_continuous X Y V W).intervalIntegrable (μ := volume) (-1) 1
  refine intervalIntegral.integral_mono_on (by norm_num) (hi.mono_fun ?_ ?_) hi
    fun s _ => (le_abs_self _).trans (hle s)
  · exact ((sgnC_measurable A B).aestronglyMeasurable.mul (by fun_prop :
      Continuous fun s : ℝ => kap ((Y - s * X) ^ 2 + s ^ 2) * (W - s * V)).aestronglyMeasurable)
  · refine Eventually.of_forall fun s => ?_
    simp only [Real.norm_eq_abs]
    exact (hle s).trans (le_abs_self _)

private theorem dcalC_self (A B X Y : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    dcalC A B X Y (c * A) (c * B) = crofA X Y (c * A) (c * B) := by
  rw [crofA_eq_interval, dcalC]
  apply intervalIntegral.integral_congr
  intro s _
  simp only
  have h1 : c * B - s * (c * A) = c * (B - s * A) := by ring
  rw [h1, abs_mul, abs_of_nonneg hc, sgnC]
  have h2 := sign_mul_self (B - s * A)
  linear_combination (kap ((Y - s * X) ^ 2 + s ^ 2) * c) * h2

end

/-! ### The Crofton seminorm in stereographic coordinates -/

section

open Set Filter MeasureTheory Topology
open scoped ContDiff

private theorem crofS_nonneg (α β α' β' : ℝ) : 0 ≤ crofS α β α' β' := crof_nonneg _ _ _

private theorem crofS_smul (α β α' β' c : ℝ) :
    crofS α β (c * α') (c * β') = |c| * crofS α β α' β' := by
  unfold crofS
  rw [← crof_smul]
  congr 1 <;> ring

private theorem crofS_vec_zero (α β : ℝ) : crofS α β 0 0 = 0 := by
  have := crofS_smul α β 0 0 0
  simpa using this

/-- The Crofton seminorm vanishes off an annulus. -/
private theorem crofS_zero {α β : ℝ} (h : ¬ (1 / 9 < α ^ 2 + β ^ 2 ∧ α ^ 2 + β ^ 2 < 25 / 4))
    (α' β' : ℝ) :
    crofS α β α' β' = 0 := by
  set N := α ^ 2 + β ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  rcases hN0.eq_or_lt with h0 | h0
  · have ha : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have hb : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    subst ha hb
    have := crof_smul 0 0 0 0
    simp at this
    simp [crofS, this]
  · apply crof_zero
    rw [← hN, div_pow, mul_pow, Real.sq_sqrt hN0, one_le_div (by positivity)]
    rw [not_and_or, not_lt, not_lt] at h
    rcases h with h | h <;> nlinarith

private theorem crofS_le {α β : ℝ} (h1 : 1 / 9 < α ^ 2 + β ^ 2) (h2 : α ^ 2 + β ^ 2 < 25 / 4)
    (α' β' : ℝ) :
    crofS α β α' β' ≤ 32 * rndS α β α' β' := by
  unfold crofS rndS
  refine (crof_le _ _ _).trans ?_
  set N := α ^ 2 + β ^ 2 with hN
  set L := √(α' ^ 2 + β' ^ 2) with hL
  have hN0 : 0 < N := by linarith
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hs0 : 0 < √N := Real.sqrt_pos.mpr hN0
  have hsN : √N ^ 2 = N := Real.sq_sqrt hN0.le
  have hsL : L ^ 2 = α' ^ 2 + β' ^ 2 := Real.sq_sqrt (by positivity)
  have hs1 : 1 / 3 ≤ √N := Real.le_sqrt_of_sq_le (by linarith)
  have b1 : |α * α' + β * β'| ≤ √N * L := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hsN, hsL, hN]
    nlinarith [sq_nonneg (α * β' - β * α')]
  have b2 : |α * β' - β * α'| ≤ √N * L := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hsN, hsL, hN]
    nlinarith [sq_nonneg (α * α' + β * β')]
  have c1 : |(N + 1) * (α * α' + β * β') / (2 * (N * √N))| ≤ 5 * (2 * L / (1 + N)) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < N + 1),
      abs_of_pos (by positivity : 0 < 2 * (N * √N)), div_le_iff₀ (by positivity)]
    have : (N + 1) * |α * α' + β * β'| ≤ (N + 1) * (√N * L) := by gcongr
    refine this.trans ?_
    rw [show 5 * (2 * L / (1 + N)) * (2 * (N * √N)) = (20 * N / (1 + N)) * (√N * L) by
      field_simp; ring]
    gcongr
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have c2 : |(α * β' - β * α') / N| ≤ 11 * (2 * L / (1 + N)) := by
    rw [abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
    refine b2.trans ?_
    have : 11 * (2 * L / (1 + N)) * N = (22 * √N / (1 + N)) * (√N * L) := by
      nth_rw 2 [← hsN]; field_simp; ring
    rw [this]
    refine le_mul_of_one_le_left (by positivity) ?_
    rw [one_le_div (by positivity)]
    linarith
  linarith

/-- The coordinate change entering the Crofton seminorm. -/
private def cMap (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((p.1 ^ 2 + p.2.1 ^ 2 - 1) / (2 * √(p.1 ^ 2 + p.2.1 ^ 2)),
    (p.1 ^ 2 + p.2.1 ^ 2 + 1) * (p.1 * p.2.2.1 + p.2.1 * p.2.2.2) /
      (2 * ((p.1 ^ 2 + p.2.1 ^ 2) * √(p.1 ^ 2 + p.2.1 ^ 2))),
    (p.1 * p.2.2.2 - p.2.1 * p.2.2.1) / (p.1 ^ 2 + p.2.1 ^ 2))

private theorem crofS_eq_cMap : (fun p : ℝ × ℝ × ℝ × ℝ => crofS p.1 p.2.1 p.2.2.1 p.2.2.2) =
    (fun q : ℝ × ℝ × ℝ => crof q.1 q.2.1 q.2.2) ∘ cMap := rfl

private theorem crofS_contDiffAt {α β α' β' : ℝ} (hN : 0 < α ^ 2 + β ^ 2) (hv : α' ≠ 0 ∨ β' ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => crofS p.1 p.2.1 p.2.2.1 p.2.2.2) (α, β, α', β') := by
  have hN' : (fun p : ℝ × ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2) (α, β, α', β') ≠ 0 := hN.ne'
  have hs0 : √(α ^ 2 + β ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2) (α, β, α', β') := by
    fun_prop
  have h2 := h1.sqrt hN'
  have e1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ =>
      ((p.1 ^ 2 + p.2.1 ^ 2 - 1) / (2 * √(p.1 ^ 2 + p.2.1 ^ 2)))) (α, β, α', β') :=
    (h1.sub contDiffAt_const).div (contDiffAt_const.mul h2) (mul_ne_zero two_ne_zero hs0)
  have e2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ =>
      ((p.1 ^ 2 + p.2.1 ^ 2 + 1) * (p.1 * p.2.2.1 + p.2.1 * p.2.2.2) /
        (2 * ((p.1 ^ 2 + p.2.1 ^ 2) * √(p.1 ^ 2 + p.2.1 ^ 2))))) (α, β, α', β') :=
    ((h1.add contDiffAt_const).mul (by fun_prop)).div (contDiffAt_const.mul (h1.mul h2))
      (mul_ne_zero two_ne_zero (mul_ne_zero hN.ne' hs0))
  have e3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ =>
      ((p.1 * p.2.2.2 - p.2.1 * p.2.2.1) / (p.1 ^ 2 + p.2.1 ^ 2))) (α, β, α', β') :=
    ContDiffAt.div (by fun_prop) h1 hN.ne'
  have h4 : (α ^ 2 + β ^ 2 + 1) * (α * α' + β * β') /
        (2 * ((α ^ 2 + β ^ 2) * √(α ^ 2 + β ^ 2))) ≠ 0 ∨
      (α * β' - β * α') / (α ^ 2 + β ^ 2) ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨q1, q2⟩ := hcon
    rw [div_eq_zero_iff, or_iff_left hN.ne'] at q2
    rw [div_eq_zero_iff, or_iff_left (mul_ne_zero two_ne_zero (mul_ne_zero hN.ne' hs0)),
      mul_eq_zero, or_iff_right (by positivity)] at q1
    have q3 : (α ^ 2 + β ^ 2) * (α' ^ 2 + β' ^ 2) = 0 := by
      linear_combination (α * α' + β * β') * q1 + (α * β' - β * α') * q2
    rw [mul_eq_zero, or_iff_right hN.ne'] at q3
    rcases hv with hv | hv <;> have := pow_pos (abs_pos.mpr hv) 2 <;> rw [sq_abs] at this <;>
      nlinarith [sq_nonneg α', sq_nonneg β']
  have h5 : ContDiffAt ℝ ∞ cMap (α, β, α', β') := e1.prodMk (e2.prodMk e3)
  have h6 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => crof q.1 q.2.1 q.2.2) (cMap (α, β, α', β')) :=
    crof_contDiffAt h4
  rw [crofS_eq_cMap]
  exact h6.comp (α, β, α', β') h5

private theorem crofS_continuousAt {α β α' β' : ℝ} (hN : 0 < α ^ 2 + β ^ 2) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => crofS p.1 p.2.1 p.2.2.1 p.2.2.2) (α, β, α', β') := by
  have hs0 : √(α ^ 2 + β ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hn : α ^ 2 + β ^ 2 ≠ 0 := hN.ne'
  have a0 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2) (α, β, α', β') := by
    fun_prop
  have a1 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => √(p.1 ^ 2 + p.2.1 ^ 2)) (α, β, α', β') :=
    a0.sqrt
  have a2 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => p.1 * p.2.2.1 + p.2.1 * p.2.2.2)
      (α, β, α', β') := by fun_prop
  have a3 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => p.1 * p.2.2.2 - p.2.1 * p.2.2.1)
      (α, β, α', β') := by fun_prop
  have e : ContinuousAt cMap (α, β, α', β') :=
    ((a0.sub continuousAt_const).div (continuousAt_const.mul a1)
      (mul_ne_zero two_ne_zero hs0)).prodMk
    ((((a0.add continuousAt_const).mul a2).div (continuousAt_const.mul (a0.mul a1))
      (mul_ne_zero two_ne_zero (mul_ne_zero hn hs0))).prodMk (a3.div a0 hn))
  rw [crofS_eq_cMap]
  exact crof_continuous.continuousAt.comp e

private theorem crofS_add_le (α β a b a' b' : ℝ) :
    crofS α β (a + a') (b + b') ≤ crofS α β a b + crofS α β a' b' := by
  have key : ∀ r p q p' q', crof r (p + p') (q + q') ≤ crof r p q + crof r p' q' := by
    intro r p q p' q'
    have h1 := crof_convex r ((p + p') / 2) ((q + q') / 2) ((p - p') / 2) ((q - q') / 2)
    have h2 := crof_smul r ((p + p') / 2) ((q + q') / 2) 2
    rw [show 2 * ((p + p') / 2) = p + p' by ring, show 2 * ((q + q') / 2) = q + q' by ring,
      abs_two] at h2
    rw [h2]
    refine h1.trans (le_of_eq ?_)
    congr 2 <;> ring
  unfold crofS
  refine le_trans (le_of_eq ?_) (key _ _ _ _ _)
  congr 1 <;> ring

private theorem crofS_pos : 0 < crofS 1 0 1 0 := by
  have h : crofS 1 0 1 0 = crof 0 1 0 := by
    unfold crofS; norm_num
  rw [h]; exact crof_pos

end

/-! ### The gnomonic change of coordinates -/

section

open Set Filter Topology
open scoped ContDiff

/-- First rotated coordinate. -/
private def rA (e : ℝ × ℝ) (q : E2) : ℝ := q 0 * e.1 + q 1 * e.2

/-- Second rotated coordinate. -/
private def rB (e : ℝ × ℝ) (q : E2) : ℝ := q 1 * e.1 - q 0 * e.2

/-- The gnomonic coordinates. -/
private def gno (e : ℝ × ℝ) (q : E2) : ℝ × ℝ :=
  (rB e q / rA e q, (rA e q ^ 2 + rB e q ^ 2 - 1) / (2 * rA e q))

/-- The denominator in the inverse gnomonic coordinates. -/
private def gT (w : ℝ × ℝ) : ℝ := √(1 + w.1 ^ 2 + w.2 ^ 2) - w.2

/-- The inverse of the gnomonic coordinates. -/
private def ung (e : ℝ × ℝ) (w : ℝ × ℝ) : E2 :=
  WithLp.toLp 2 ![(e.1 - w.1 * e.2) / gT w, (e.2 + w.1 * e.1) / gT w]

private theorem gT_pos (w : ℝ × ℝ) : 0 < gT w := by
  unfold gT
  have : w.2 < √(1 + w.1 ^ 2 + w.2 ^ 2) := by
    apply Real.lt_sqrt_of_sq_lt; nlinarith [sq_nonneg w.1]
  linarith

private theorem rA_sq {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) (q : E2) :
    rA e q ^ 2 + rB e q ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  unfold rA rB
  linear_combination (q 0 ^ 2 + q 1 ^ 2) * he

private theorem rnd_rot {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) (q ξ : E2) :
    rndS (rA e q) (rB e q) (rA e ξ) (rB e ξ) = rndS (q 0) (q 1) (ξ 0) (ξ 1) := by
  unfold rndS
  rw [rA_sq he, rA_sq he]

private theorem crof_rot {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) (q ξ : E2) :
    crofS (rA e q) (rB e q) (rA e ξ) (rB e ξ) = crofS (q 0) (q 1) (ξ 0) (ξ 1) := by
  unfold crofS
  rw [rA_sq he]
  have h1 : rA e q * rA e ξ + rB e q * rB e ξ = q 0 * ξ 0 + q 1 * ξ 1 := by
    unfold rA rB; linear_combination (q 0 * ξ 0 + q 1 * ξ 1) * he
  have h2 : rA e q * rB e ξ - rB e q * rA e ξ = q 0 * ξ 1 - q 1 * ξ 0 := by
    unfold rA rB; linear_combination (q 0 * ξ 1 - q 1 * ξ 0) * he
  rw [h1, h2]

private theorem rA_ung {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) (w : ℝ × ℝ) :
    rA e (ung e w) = 1 / gT w := by
  have h := gT_pos w
  simp only [rA, ung, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  linear_combination he

private theorem rB_ung {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) (w : ℝ × ℝ) :
    rB e (ung e w) = w.1 / gT w := by
  have h := gT_pos w
  simp only [rB, ung, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  linear_combination w.1 * he

private theorem gno_ung {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) (w : ℝ × ℝ) :
    gno e (ung e w) = w := by
  have h := gT_pos w
  have hs : √(1 + w.1 ^ 2 + w.2 ^ 2) ^ 2 = 1 + w.1 ^ 2 + w.2 ^ 2 := Real.sq_sqrt (by positivity)
  rw [gno, rA_ung he, rB_ung he]
  ext
  · simp only
    field_simp
  · simp only
    have h1 : 1 + w.1 ^ 2 = gT w ^ 2 + 2 * w.2 * gT w := by unfold gT; nlinarith
    field_simp
    linarith

private theorem ung_gno {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) {q : E2} (hq : 0 < rA e q) :
    ung e (gno e q) = q := by
  have h1 : gT (gno e q) = 1 / rA e q := by
    have h2 : 1 + (gno e q).1 ^ 2 + (gno e q).2 ^ 2 =
        ((rA e q ^ 2 + rB e q ^ 2 + 1) / (2 * rA e q)) ^ 2 := by
      simp only [gno]; field_simp; ring
    rw [gT, h2, Real.sqrt_sq (by positivity)]
    simp only [gno]; field_simp; ring
  ext i
  fin_cases i
  · simp only [ung, h1]
    simp only [gno]
    simp
    field_simp
    unfold rA rB
    linear_combination q 0 * he
  · simp only [ung, h1]
    simp only [gno]
    simp
    field_simp
    unfold rA rB
    linear_combination q 1 * he

private theorem ung_contDiff (e : ℝ × ℝ) : ContDiff ℝ ∞ (ung e) := by
  have h1 : ContDiff ℝ ∞ gT := by
    unfold gT
    refine ContDiff.sub (ContDiff.sqrt (by fun_prop) fun w => ?_) contDiff_snd
    positivity
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simp only [ung, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    exact ContDiff.div (by fun_prop) h1 fun w => (gT_pos w).ne'
  · simp only [ung, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ContDiff.div (by fun_prop) h1 fun w => (gT_pos w).ne'

/-- Derivative of the gnomonic coordinates along a curve. -/
private theorem gno_deriv {e : ℝ × ℝ} {f : ℝ → E2} {ξ : E2} {t : ℝ} (hf : HasDerivAt f ξ t)
    (h : 0 < rA e (f t)) :
    HasDerivAt (fun t => (gno e (f t)).1) (dX (rA e (f t)) (rB e (f t)) (rA e ξ) (rB e ξ)) t ∧
    HasDerivAt (fun t => (gno e (f t)).2) (dY (rA e (f t)) (rB e (f t)) (rA e ξ) (rB e ξ)) t := by
  have c (i : Fin 2) : HasDerivAt (fun t => f t i) (ξ i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hf
  have hA : HasDerivAt (fun t => rA e (f t)) (rA e ξ) t :=
    ((c 0).mul_const e.1).add ((c 1).mul_const e.2)
  have hB : HasDerivAt (fun t => rB e (f t)) (rB e ξ) t :=
    ((c 1).mul_const e.1).sub ((c 0).mul_const e.2)
  constructor
  · exact hB.div hA h.ne'
  · have h1 : HasDerivAt (fun t => rA e (f t) ^ 2 + rB e (f t) ^ 2 - 1)
        (2 * (rA e (f t) * rA e ξ + rB e (f t) * rB e ξ)) t := by
      refine (((hA.pow 2).add (hB.pow 2)).sub_const 1).congr_deriv ?_
      simp; ring
    exact h1.div (hA.const_mul 2) (mul_ne_zero two_ne_zero h.ne')

/-- The calibration of the first metric. -/
private def cR (d w : ℝ × ℝ) : ℝ := calR d.1 d.2 w.1 w.2

/-- The calibration of the second metric. -/
private def cG (d w : ℝ × ℝ) : ℝ := calR d.1 d.2 w.1 w.2 + calC d.1 d.2 w.1 w.2

private theorem pair_ne {d : ℝ × ℝ} (h : d ≠ 0) : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  exact h (Prod.ext hcon.1 hcon.2)

/-- Coordinates of an affine line. -/
private theorem line_deriv (a v : ℝ × ℝ) (t : ℝ) : HasDerivAt (fun t : ℝ => a.1 + t * v.1) v.1 t ∧
    HasDerivAt (fun t : ℝ => a.2 + t * v.2) v.2 t := by
  constructor
  · simpa using ((hasDerivAt_id t).mul_const v.1).const_add a.1
  · simpa using ((hasDerivAt_id t).mul_const v.2).const_add a.2

private theorem crofA_nonneg (X Y V W : ℝ) : 0 ≤ crofA X Y V W :=
  MeasureTheory.integral_nonneg fun _ => mul_nonneg (kap_nonneg _) (abs_nonneg _)

private theorem rndA_nonneg (X Y V W : ℝ) : 0 ≤ rndA X Y V W :=
  div_nonneg (Real.sqrt_nonneg _) (by positivity)

/-- The calibrations increase in their own direction. -/
private theorem cal_mono {d : ℝ × ℝ} (hd : d ≠ 0) (a : ℝ × ℝ) {c : ℝ} (hc : 0 ≤ c) :
    cR d a ≤ cR d (a + c • d) ∧ cG d a ≤ cG d (a + c • d) := by
  have hd' := pair_ne hd
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cR d (a.1 + t * (c * d.1), a.2 + t * (c * d.2)))
      (rndA (a.1 + t * (c * d.1)) (a.2 + t * (c * d.2)) (c * d.1) (c * d.2)) t := fun t => by
    obtain ⟨e1, e2⟩ := line_deriv a (c * d.1, c * d.2) t
    exact (calR_hasDerivAt hd' e1 e2).congr_deriv (dcalR_self hd' _ _ hc)
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cG d (a.1 + t * (c * d.1), a.2 + t * (c * d.2)))
      (rndA (a.1 + t * (c * d.1)) (a.2 + t * (c * d.2)) (c * d.1) (c * d.2) +
        crofA (a.1 + t * (c * d.1)) (a.2 + t * (c * d.2)) (c * d.1) (c * d.2)) t := fun t => by
    obtain ⟨e1, e2⟩ := line_deriv a (c * d.1, c * d.2) t
    exact (h1 t).add ((calC_hasDerivAt d.1 d.2 e1 e2).congr_deriv (dcalC_self _ _ _ _ hc))
  have m1 := monotone_of_hasDerivAt_nonneg h1 fun t => rndA_nonneg _ _ _ _
  have m2 := monotone_of_hasDerivAt_nonneg h2 fun t => add_nonneg (rndA_nonneg _ _ _ _)
    (crofA_nonneg _ _ _ _)
  have e0 : (a.1 + (0 : ℝ) * (c * d.1), a.2 + (0 : ℝ) * (c * d.2)) = a := by ext <;> simp
  have e1 : (a.1 + (1 : ℝ) * (c * d.1), a.2 + (1 : ℝ) * (c * d.2)) = a + c • d := by ext <;> simp
  have q1 := m1 zero_le_one
  have q2 := m2 zero_le_one
  simp only [e0, e1] at q1 q2
  exact ⟨q1, q2⟩

/-- The round calibration grows strictly less in any other direction. -/
private theorem cR_strict {d : ℝ × ℝ} (hd : d ≠ 0) {a b : ℝ × ℝ}
    (h : ¬ ∃ c : ℝ, 0 ≤ c ∧ b - a = c • d) : cR d b - cR d a < cR (b - a) b - cR (b - a) a := by
  set v := b - a with hv
  have hd' := pair_ne hd
  have hv0 : v ≠ 0 := fun h0 => h ⟨0, le_rfl, by rw [h0, zero_smul]⟩
  have hv' := pair_ne hv0
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cR v (a.1 + t * v.1, a.2 + t * v.2) -
      cR d (a.1 + t * v.1, a.2 + t * v.2))
      (dcalR v.1 v.2 (a.1 + t * v.1) (a.2 + t * v.2) v.1 v.2 -
        dcalR d.1 d.2 (a.1 + t * v.1) (a.2 + t * v.2) v.1 v.2) t := fun t => by
    obtain ⟨e1, e2⟩ := line_deriv a v t
    exact (calR_hasDerivAt hv' e1 e2).sub (calR_hasDerivAt hd' e1 e2)
  have m1 := strictMono_of_hasDerivAt_pos h1 fun t => by
    have h2 := dcalR_self hv' (a.1 + t * v.1) (a.2 + t * v.2) (zero_le_one' ℝ)
    rw [one_mul, one_mul] at h2
    rw [h2, sub_pos]
    refine dcalR_lt hd' _ _ ?_
    rintro ⟨c, hc, h3, h4⟩
    exact h ⟨c, hc, Prod.ext h3 h4⟩
  have q1 := m1 zero_lt_one
  have e0 : (a.1 + (0 : ℝ) * v.1, a.2 + (0 : ℝ) * v.2) = a := by ext <;> simp
  have e1 : (a.1 + (1 : ℝ) * v.1, a.2 + (1 : ℝ) * v.2) = b := by ext <;> simp [hv]
  simp only [e0, e1] at q1
  linarith

end

/-! ### Strong convexity of a Euclidean norm plus a convex homogeneous function -/

section

open Set Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E]

section
variable [NormedSpace ℝ E]

private theorem hess_sq {f : E → ℝ} {v : E} (hf : ContDiffAt ℝ 2 f v) (w : E) :
    fderiv ℝ (fderiv ℝ fun u => f u ^ 2) v w w =
      2 * (fderiv ℝ f v w) ^ 2 + 2 * f v * fderiv ℝ (fderiv ℝ f) v w w := by
  have h1 : ∀ᶠ u in 𝓝 v, DifferentiableAt ℝ f u :=
    (hf.eventually (by simp)).mono fun u hu => hu.differentiableAt (by simp)
  have h2 : (fderiv ℝ fun u => f u ^ 2) =ᶠ[𝓝 v] fun u => (2 * f u) • fderiv ℝ f u := by
    filter_upwards [h1] with u hu
    rw [(hu.hasFDerivAt.pow 2).fderiv]
    simp
  have h3 : DifferentiableAt ℝ (fderiv ℝ f) v :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [h2.fderiv_eq]
  have h4 : HasFDerivAt (fun u => (2 * f u) • fderiv ℝ f u) _ v :=
    (h1.self_of_nhds.hasFDerivAt.const_mul 2).smul h3.hasFDerivAt
  rw [h4.fderiv]
  simp
  ring

/-- The second derivative of a convex function is nonnegative. -/
private theorem hess_convex {f : E → ℝ} {v : E} (hf : ContDiffAt ℝ 2 f v) (hc : ConvexOn ℝ univ f)
    (w : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) v w w := by
  have h1 : ∀ᶠ u in 𝓝 v, DifferentiableAt ℝ f u :=
    (hf.eventually (by simp)).mono fun u hu => hu.differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) v :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  obtain ⟨ε, hε, hd⟩ := Metric.eventually_nhds_iff_ball.mp h1
  exact MathlibExt.Analysis.Convex.SecondOrderCondition.hessian_nonneg_of_convexOn
    Metric.isOpen_ball (hc.subset (subset_univ _) (convex_ball v ε))
    (fun z hz => (hd z hz).hasFDerivAt) (Metric.mem_ball_self hε) h2.hasFDerivAt w

end

/-- Strong convexity of a Euclidean norm plus a convex homogeneous function. -/
private theorem hess_norm_add [InnerProductSpace ℝ E] {A : ℝ} (hA : 0 < A) {H : E → ℝ} {v w : E}
    (hv : v ≠ 0) (hw : w ≠ 0) (hH : ContDiffAt ℝ 2 H v) (hc : ConvexOn ℝ univ H)
    (h0 : ∀ u, 0 ≤ H u) (hh : ∀ (c : ℝ) (u : E), 0 < c → H (c • u) = c * H u) :
    0 < fderiv ℝ (fderiv ℝ fun u => (A * ‖u‖ + H u) ^ 2) v w w := by
  have hn : ContDiffAt ℝ 2 (fun u : E => ‖u‖) v := contDiffAt_norm ℝ hv
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hG : ContDiffAt ℝ 2 (fun u => A * ‖u‖ + H u) v := (contDiffAt_const.mul hn).add hH
  rw [hess_sq hG]
  have hdn : ∀ᶠ u in 𝓝 v, DifferentiableAt ℝ (fun u : E => ‖u‖) u :=
    (hn.eventually (by simp)).mono fun u hu => hu.differentiableAt (by simp)
  have hdH : ∀ᶠ u in 𝓝 v, DifferentiableAt ℝ H u :=
    (hH.eventually (by simp)).mono fun u hu => hu.differentiableAt (by simp)
  have h1 : fderiv ℝ (fun u => A * ‖u‖ + H u) =ᶠ[𝓝 v]
      fun u => A • fderiv ℝ (fun u : E => ‖u‖) u + fderiv ℝ H u := by
    filter_upwards [hdn, hdH] with u h1 h2
    exact ((h1.hasFDerivAt.const_mul A).add h2.hasFDerivAt).fderiv
  have h2 : DifferentiableAt ℝ (fderiv ℝ fun u : E => ‖u‖) v :=
    (hn.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (fderiv ℝ H) v :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h4 : fderiv ℝ (fderiv ℝ fun u => A * ‖u‖ + H u) v w w =
      A * fderiv ℝ (fderiv ℝ fun u : E => ‖u‖) v w w + fderiv ℝ (fderiv ℝ H) v w w := by
    have h5 : HasFDerivAt (fun u => A • fderiv ℝ (fun u : E => ‖u‖) u + fderiv ℝ H u) _ v :=
      (h2.hasFDerivAt.const_smul A).add h3.hasFDerivAt
    rw [h1.fderiv_eq, h5.fderiv]
    simp
  have h5 := hess_convex hH hc w
  -- the Euclidean part
  have h6 := hess_sq hn w
  rw [fderiv_fderiv_norm_sq_apply] at h6
  have h7 : fderiv ℝ (fun u : E => ‖u‖) v w = inner ℝ v w / ‖v‖ := by
    have h8 : HasFDerivAt (fun u : E => ‖u‖) (fderiv ℝ (fun u : E => ‖u‖) v) v :=
      hdn.self_of_nhds.hasFDerivAt
    have h9 := (h8.pow 2).unique (hasStrictFDerivAt_norm_sq v).hasFDerivAt
    have h10 := DFunLike.congr_fun h9 w
    simp at h10
    rw [eq_div_iff hnv.ne']
    linarith
  rw [h7] at h6
  have hww : (inner ℝ w w : ℝ) = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have hcs : (inner ℝ v w : ℝ) ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    have := abs_real_inner_le_norm v w
    rw [← sq_abs, ← mul_pow]
    gcongr
  have h8 : 0 ≤ fderiv ℝ (fderiv ℝ fun u : E => ‖u‖) v w w := by
    have h9 : ‖v‖ * fderiv ℝ (fderiv ℝ fun u : E => ‖u‖) v w w =
        ‖w‖ ^ 2 - (inner ℝ v w / ‖v‖) ^ 2 := by linarith
    have h10 : (inner ℝ v w / ‖v‖) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]; linarith
    by_contra hcon
    have := mul_neg_of_pos_of_neg hnv (not_le.mp hcon)
    linarith
  have hGv : 0 < A * ‖v‖ + H v := by have := h0 v; positivity
  rw [h4]
  by_cases hpar : fderiv ℝ (fderiv ℝ fun u : E => ‖u‖) v w w = 0
  · -- the direction is parallel to the base vector
    have h9 : (inner ℝ v w : ℝ) ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [hpar] at h6
      have : ‖w‖ ^ 2 = (inner ℝ v w / ‖v‖) ^ 2 := by linarith
      rw [this, div_pow]; field_simp
    have h10 : w = (inner ℝ v w / ‖v‖ ^ 2) • v := by
      rw [← sub_eq_zero, ← norm_eq_zero, ← pow_eq_zero_iff (two_ne_zero),
        ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm v w]
      simp
      field_simp
      linarith
    set c := inner ℝ v w / ‖v‖ ^ 2 with hc0
    have hcne : c ≠ 0 := by rintro h; rw [h, zero_smul] at h10; exact hw h10
    have h11 : fderiv ℝ (fun u => A * ‖u‖ + H u) v v = A * ‖v‖ + H v := by
      have h12 : HasDerivAt (fun t : ℝ => t • v) v 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
      have h13 : HasFDerivAt (fun u => A * ‖u‖ + H u) (fderiv ℝ (fun u => A * ‖u‖ + H u) v)
          ((1 : ℝ) • v) := by
        simpa using (hG.differentiableAt (by simp)).hasFDerivAt
      have h14 := h13.comp_hasDerivAt (1 : ℝ) h12
      have h15 : HasDerivAt (fun t : ℝ => t * (A * ‖v‖ + H v)) (A * ‖v‖ + H v) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const (A * ‖v‖ + H v)
      refine h14.unique (h15.congr_of_eventuallyEq ?_)
      filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
      simp only [Function.comp_apply]
      rw [hh t v ht, norm_smul, Real.norm_of_nonneg ht.le]
      ring
    have h16 : fderiv ℝ (fun u => A * ‖u‖ + H u) v w = c * (A * ‖v‖ + H v) := by
      rw [h10, map_smul, h11, smul_eq_mul]
    rw [h16, hpar]
    have : 0 < (c * (A * ‖v‖ + H v)) ^ 2 := by positivity
    have := mul_nonneg hGv.le h5
    nlinarith
  · have h9 := lt_of_le_of_ne h8 (Ne.symm hpar)
    have h10 : 0 < (A * ‖v‖ + H v) * (A * fderiv ℝ (fderiv ℝ fun u : E => ‖u‖) v w w +
      fderiv ℝ (fderiv ℝ H) v w w) := mul_pos hGv (by positivity)
    nlinarith [sq_nonneg (fderiv ℝ (fun u => A * ‖u‖ + H u) v w)]

end

/-! ### Distances and lengths of a reversible Finsler metric -/

section

open Bundle Manifold Set Filter Topology MeasureTheory
open scoped Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Length of a path for a Finsler metric. -/
private def flen (F : FinslerMetric I M) (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b, ENNReal.ofReal (F ⟨γ t, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)⟩)

private theorem fin_zero (F : FinslerMetric I M) (x : M) : F ⟨x, (0 : TangentSpace I x)⟩ = 0 := by
  have h := F.homogeneous x (0 : TangentSpace I x) 2 (by norm_num)
  rw [smul_zero] at h
  linarith

private theorem fin_nonneg (F : FinslerMetric I M) (v : TangentBundle I M) : 0 ≤ F v := by
  obtain ⟨x, v⟩ := v
  by_cases h : v = 0
  · subst h; exact (fin_zero F x).ge
  · exact (F.pos ⟨x, v⟩ h).le

/-- The extended norm of a Finsler metric. -/
@[reducible] private def finENorm (F : FinslerMetric I M) (x : M) : ENorm (TangentSpace I x) :=
  ⟨fun v => ENNReal.ofReal (F ⟨x, v⟩)⟩

private theorem finENorm_smul (F : FinslerMetric I M) (hF : F.IsReversible) (x : M) :
    letI := finENorm F x
    ENormSMulClass ℝ (TangentSpace I x) := by
  let instFin := finENorm F x
  refine ⟨fun c v => ?_⟩
  change ENNReal.ofReal (F ⟨x, c • v⟩) = ‖c‖ₑ * ENNReal.ofReal (F ⟨x, v⟩)
  have h : F ⟨x, c • v⟩ = |c| * F ⟨x, v⟩ := by
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have h1 := hF ⟨x, c • v⟩
      have h2 := F.homogeneous x v (-c) (by linarith)
      rw [abs_of_neg hc, ← h2, ← h1, neg_smul]
    · rw [zero_smul, abs_zero, zero_mul]; exact fin_zero F x
    · rw [abs_of_pos hc]; exact F.homogeneous x v c hc
  rw [h, ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs]

private theorem fedist_eq (F : FinslerMetric I M) (x y : M) :
    F.edist x y = @riemannianEDist E _ _ H _ I M _ _ (fun x => finENorm F x) x y := by
  let instFin : ∀ x : M, ENorm (TangentSpace I x) := fun x => finENorm F x
  exact (riemannianEDist_def I x y).symm

private theorem flen_eq (F : FinslerMetric I M) (γ : ℝ → M) (a b : ℝ) :
    flen F γ a b = @pathELength E _ _ H _ I M _ _ (fun x => finENorm F x) γ a b := by
  let instFin : ∀ x : M, ENorm (TangentSpace I x) := fun x => finENorm F x
  exact (pathELength_eq_lintegral_mfderiv_Icc (M := M) (I := I) (γ := γ) (a := a) (b := b)).symm

private theorem edist_le_flen (F : FinslerMetric I M) (hF : F.IsReversible) {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) (hab : a ≤ b) :
    F.edist (γ a) (γ b) ≤ flen F γ a b := by
  let instFin : ∀ x : M, ENorm (TangentSpace I x) := fun x => finENorm F x
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace I x) := fun x => finENorm_smul F hF x
  rw [fedist_eq, flen_eq]
  exact riemannianEDist_le_pathELength hγ rfl rfl hab

private theorem exists_flen_lt (F : FinslerMetric I M) (hF : F.IsReversible) {x y : M} {r : ℝ≥0∞}
    (h : F.edist x y < r) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧ flen F γ 0 1 < r := by
  let instFin : ∀ x : M, ENorm (TangentSpace I x) := fun x => finENorm F x
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace I x) := fun x => finENorm_smul F hF x
  rw [fedist_eq] at h
  obtain ⟨γ, h0, h1, h2, h3, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt (I := I) h zero_lt_one
  exact ⟨γ, h0, h1, h2, by rw [flen_eq]; exact h3⟩

private theorem fedist_self (F : FinslerMetric I M) (hF : F.IsReversible) (x : M) :
    F.edist x x = 0 := by
  let instFin : ∀ x : M, ENorm (TangentSpace I x) := fun x => finENorm F x
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace I x) := fun x => finENorm_smul F hF x
  simp only [fedist_eq]
  exact riemannianEDist_self (M := M) (I := I)

private theorem fedist_comm (F : FinslerMetric I M) (hF : F.IsReversible) (x y : M) :
    F.edist x y = F.edist y x := by
  let instFin : ∀ x : M, ENorm (TangentSpace I x) := fun x => finENorm F x
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace I x) := fun x => finENorm_smul F hF x
  simp only [fedist_eq]
  exact riemannianEDist_comm (M := M) (I := I)

private theorem fedist_triangle (F : FinslerMetric I M) (hF : F.IsReversible) (x y z : M) :
    F.edist x z ≤ F.edist x y + F.edist y z := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let instFin : ∀ x : M, ENorm (TangentSpace I x) := fun x => finENorm F x
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace I x) := fun x => finENorm_smul F hF x
  simp only [fedist_eq]
  exact riemannianEDist_triangle (M := M) (I := I)

/-- The extended pseudometric space (`PseudoEMetricSpace`) of a reversible Finsler metric. -/
@[reducible] private def finSpace (F : FinslerMetric I M) (hF : F.IsReversible) :
    PseudoEMetricSpace M where
  edist := F.edist
  edist_self := fedist_self F hF
  edist_comm := fedist_comm F hF
  edist_triangle := fedist_triangle F hF

private theorem flen_mono {F G : FinslerMetric I M} {γ : ℝ → M} {a b : ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ t ∈ Icc a b, F ⟨γ t, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)⟩ ≤
      K * G ⟨γ t, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)⟩) :
    flen F γ a b ≤ ENNReal.ofReal K * flen G γ a b := by
  unfold flen
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  rw [← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal (h t ht)

private theorem fedist_mono {F G : FinslerMetric I M} (hF : F.IsReversible) (hG : G.IsReversible)
    {K : ℝ}
    (hK : 0 < K) (h : ∀ v, F v ≤ K * G v) (x y : M) :
    F.edist x y ≤ ENNReal.ofReal K * G.edist x y := by
  have hK' : ENNReal.ofReal K ≠ 0 := by simpa using hK
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hK') (Or.inl ENNReal.ofReal_ne_top)]
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨γ, h0, h1, h2, h3⟩ := exists_flen_lt G hG hr
  refine lt_of_le_of_lt ?_ h3
  rw [ENNReal.div_le_iff_le_mul (Or.inl hK') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  have h4 := edist_le_flen F hF (γ := γ) (a := 0) (b := 1) h2.contMDiffOn zero_le_one
  rw [h0, h1] at h4
  exact h4.trans (flen_mono hK.le fun t _ => h _)

/-- The speed of a `C¹` path is continuous. -/
private theorem speed_continuous (F : FinslerMetric I M) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) :
    Continuous fun t => F ⟨γ t, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)⟩ := by
  have h1 : Continuous (tangentMap 𝓘(ℝ, ℝ) I γ) := ContMDiff.continuous_tangentMap hγ le_rfl
  have h2 : Continuous fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact F.continuous_toFun.comp (h1.comp h2)

/-- Lower bound for the length by a calibrating function. -/
private theorem calib_le (F : FinslerMetric I M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, g' t ≤ F ⟨γ t, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)⟩) :
    ENNReal.ofReal (g 1 - g 0) ≤ flen F γ 0 1 := by
  have hc := speed_continuous F hγ
  have h1 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (zero_le_one' ℝ)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
    (hc.continuousOn.integrableOn_Icc) (fun t ht => hle t (Ioo_subset_Icc_self ht))
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hc.continuousOn.integrableOn_Icc
      (Eventually.of_forall fun t => fin_nonneg F _)]
  exact le_rfl

/-- The length of a calibrated path. -/
private theorem calib_eq (F : FinslerMetric I M) {γ : ℝ → M} {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, F ⟨γ t, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)⟩ = g' t) :
    flen F γ 0 1 = ENNReal.ofReal (g 1 - g 0) := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g' t := fun t ht => by
    rw [← heq t ht]; exact fin_nonneg F _
  have hint : IntegrableOn g' (Ioc 0 1) := intervalIntegral.integrableOn_deriv_of_nonneg
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => hg t (Ioo_subset_Icc_self ht)) (fun t ht => hpos t (Ioo_subset_Icc_self ht))
  have h1 : ∫ t in (0 : ℝ)..1, g' t = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hg t (by rwa [uIcc_of_le zero_le_one] at ht))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint)
  rw [← h1, intervalIntegral.integral_of_le zero_le_one,
    ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hpos t (Ioc_subset_Icc_self ht)),
    ← setLIntegral_congr Ioc_ae_eq_Icc.symm]
  exact setLIntegral_congr_fun measurableSet_Icc fun t ht => by rw [heq t ht]

/-- Short paths starting near a point stay near that point. -/
private theorem short_stay [RegularSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (F : FinslerMetric I M) {K : ℝ} (hK : 0 < K)
    (hF : ∀ (x : M) (v : TangentSpace I x), ‖v‖ ≤ K * F ⟨x, v⟩) {p : M} {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ → γ 0 ∈ V →
      flen F γ 0 1 < ε → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨c, hc, hcU⟩ := setOfPred_riemannianEDist_lt_subset_nhds' I hU
  have hK' : ENNReal.ofReal K ≠ 0 := by simpa using hK
  have hc2 : 0 < c / 2 := ENNReal.div_pos hc.ne' (by simp)
  refine ⟨_, eventually_riemannianEDist_lt I p hc2, c / 2 / ENNReal.ofReal K,
    ENNReal.div_pos hc2.ne' ENNReal.ofReal_ne_top, fun γ hγ h0 hl t ht => hcU ?_⟩
  have h1 : riemannianEDist I (γ 0) (γ t) ≤ pathELength I γ 0 t :=
    riemannianEDist_le_pathELength hγ.contMDiffOn rfl rfl ht.1
  have h2 : pathELength I γ 0 t ≤ ENNReal.ofReal K * flen F γ 0 1 := by
    refine (pathELength_mono le_rfl ht.2).trans ?_
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    unfold flen
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun s => ?_
    rw [← ENNReal.ofReal_mul hK.le, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hF _ _)
  have h3 : ENNReal.ofReal K * flen F γ 0 1 < c / 2 := by
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl hK') (Or.inl ENNReal.ofReal_ne_top)).mp hl
  calc riemannianEDist I p (γ t) ≤ riemannianEDist I p (γ 0) + riemannianEDist I (γ 0) (γ t) :=
        riemannianEDist_triangle
    _ < c / 2 + c / 2 := ENNReal.add_lt_add h0 ((h1.trans h2).trans_lt h3)
    _ = c := ENNReal.add_halves c

end

/-! ### Unit speed reparametrization -/

section

open Set Filter Topology

/-- A transitive relation on ordered pairs that holds locally holds globally. -/
private theorem local_to_global {R : ℝ → ℝ → Prop}
    (htrans : ∀ a b c, a ≤ b → b ≤ c → R a b → R b c → R a c)
    (hloc : ∀ t : ℝ, ∃ ε > 0, ∀ a b, |a - t| < ε → |b - t| < ε → a ≤ b → R a b)
    {a b : ℝ} (hab : a ≤ b) : R a b := by
  choose ε hε hR using hloc
  obtain ⟨t, ht0, htm, ⟨m, htb⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun s : ℝ => Subtype.val ⁻¹' Metric.ball s (ε s))
    (fun s => Metric.isOpen_ball.preimage continuous_subtype_val)
    (fun x _ => mem_iUnion.mpr ⟨x.1, by simpa using hε x.1⟩)
  have key : ∀ n, R a (t n) := by
    intro n
    induction n with
    | zero =>
      rw [ht0]
      exact hR a a a (by simpa using hε a) (by simpa using hε a) le_rfl
    | succ n ih =>
      obtain ⟨s, hs⟩ := ht n
      have hle : (t n : ℝ) ≤ t (n + 1) := htm n.le_succ
      have h1 : t n ∈ Icc (t n) (t (n + 1)) := ⟨le_rfl, htm n.le_succ⟩
      have h2 : t (n + 1) ∈ Icc (t n) (t (n + 1)) := ⟨htm n.le_succ, le_rfl⟩
      refine htrans _ _ _ (t n).2.1 hle ih (hR s _ _ ?_ ?_ hle)
      · simpa [Real.dist_eq] using hs h1
      · simpa [Real.dist_eq] using hs h2
  have := key m
  rwa [htb m le_rfl] at this

/-- A curve along which the distance is locally additive and comparable to the parameter has an
order-preserving reparametrization that locally realizes the distance at unit speed. -/
private theorem exists_unit_speed {X : Type*} [PseudoEMetricSpace X] (f : ℝ → X) {c C : ℝ}
    (hc : 0 < c)
    (hadd : ∀ t : ℝ, ∃ ε > 0, ∀ s₁ s₂ s₃, |s₁ - t| < ε → |s₃ - t| < ε → s₁ ≤ s₂ → s₂ ≤ s₃ →
      edist (f s₁) (f s₃) = edist (f s₁) (f s₂) + edist (f s₂) (f s₃))
    (hcmp : ∀ t : ℝ, ∃ ε > 0, ∀ s₁ s₂, |s₁ - t| < ε → |s₂ - t| < ε → s₁ ≤ s₂ →
      ENNReal.ofReal (c * (s₂ - s₁)) ≤ edist (f s₁) (f s₂) ∧
        edist (f s₁) (f s₂) ≤ ENNReal.ofReal (C * (s₂ - s₁))) :
    ∃ φ : ℝ ≃o ℝ, ∀ t : ℝ, ∃ ε > 0, ∀ t₁ t₂, |t₁ - t| < ε → |t₂ - t| < ε → t₁ ≤ t₂ →
      edist (f (φ t₁)) (f (φ t₂)) = ENNReal.ofReal (t₂ - t₁) := by
  -- the variation is locally the distance
  have hvar : ∀ t : ℝ, ∃ ε > 0, ∀ s₁ s₂, |s₁ - t| < ε → |s₂ - t| < ε → s₁ ≤ s₂ →
      eVariationOn f (Icc s₁ s₂) = edist (f s₁) (f s₂) := by
    intro t
    obtain ⟨ε, hε, h⟩ := hadd t
    refine ⟨ε, hε, fun s₁ s₂ h₁ h₂ h₁₂ => le_antisymm ?_
      (eVariationOn.edist_le f ⟨le_rfl, h₁₂⟩ ⟨h₁₂, le_rfl⟩)⟩
    have hin : ∀ s ∈ Icc s₁ s₂, |s - t| < ε := fun s hs => by
      rw [abs_lt] at h₁ h₂ ⊢
      constructor <;> linarith [hs.1, hs.2, h₁.1, h₂.2]
    refine iSup_le fun p => ?_
    obtain ⟨n, u, hu, hus⟩ := p
    have key : ∀ n, ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) =
        edist (f (u 0)) (f (u n)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, edist_comm (f (u (n + 1))),
          ← h _ _ _ (hin _ (hus 0)) (hin _ (hus (n + 1))) (hu (Nat.zero_le n)) (hu n.le_succ)]
    simp only
    rw [key n, h s₁ (u 0) s₂ h₁ h₂ (hus 0).1 (hus 0).2,
      h (u 0) (u n) s₂ (hin _ (hus 0)) h₂ (hu (Nat.zero_le n)) (hus n).2]
    exact (le_add_right le_rfl).trans (le_add_left le_rfl)
  have hC : 0 ≤ C := by
    obtain ⟨ε, hε, h⟩ := hcmp 0
    have h1 := h 0 (ε / 2) (by simpa using hε)
      (by rw [sub_zero, abs_of_pos (by positivity)]; linarith)
      (by positivity)
    have h2 := h1.1.trans h1.2
    have h3 : 0 < c * (ε / 2 - 0) := by simp only [sub_zero]; positivity
    have h4 : 0 < C * (ε / 2 - 0) := by
      by_contra hcon
      rw [ENNReal.ofReal_of_nonpos (not_lt.mp hcon)] at h2
      exact absurd (ENNReal.ofReal_eq_zero.mp (le_antisymm h2 bot_le)) (not_le.mpr h3)
    rw [sub_zero] at h4
    exact (pos_of_mul_pos_left h4 (by positivity)).le
  have hsplit : ∀ a b d : ℝ, a ≤ b → b ≤ d →
      eVariationOn f (Icc a d) = eVariationOn f (Icc a b) + eVariationOn f (Icc b d) := by
    intro a b d hab hbd
    have := eVariationOn.Icc_add_Icc f (s := univ) hab hbd trivial
    simpa using this.symm
  have hle : ∀ a b : ℝ, a ≤ b → eVariationOn f (Icc a b) ≤ ENNReal.ofReal (C * (b - a)) := by
    intro a b hab
    refine local_to_global (R := fun a b => eVariationOn f (Icc a b) ≤ ENNReal.ofReal (C * (b - a)))
      ?_ ?_ hab
    · intro a b d hab hbd h1 h2
      rw [hsplit a b d hab hbd]
      refine (add_le_add h1 h2).trans ?_
      rw [← ENNReal.ofReal_add (mul_nonneg hC (by linarith)) (mul_nonneg hC (by linarith))]
      exact le_of_eq (congrArg _ (by ring))
    · intro t
      obtain ⟨ε, hε, h⟩ := hcmp t
      obtain ⟨ε', hε', h'⟩ := hvar t
      refine ⟨min ε ε', lt_min hε hε', fun a b ha hb hab => ?_⟩
      rw [h' a b (ha.trans_le (min_le_right _ _)) (hb.trans_le (min_le_right _ _)) hab]
      exact (h a b (ha.trans_le (min_le_left _ _)) (hb.trans_le (min_le_left _ _)) hab).2
  have hge : ∀ a b : ℝ, a ≤ b → ENNReal.ofReal (c * (b - a)) ≤ eVariationOn f (Icc a b) := by
    intro a b hab
    refine local_to_global (R := fun a b => ENNReal.ofReal (c * (b - a)) ≤ eVariationOn f (Icc a b))
      ?_ ?_ hab
    · intro a b d hab hbd h1 h2
      rw [hsplit a b d hab hbd]
      refine le_trans ?_ (add_le_add h1 h2)
      rw [← ENNReal.ofReal_add (mul_nonneg hc.le (by linarith)) (mul_nonneg hc.le (by linarith))]
      exact le_of_eq (congrArg _ (by ring))
    · intro t
      obtain ⟨ε, hε, h⟩ := hcmp t
      obtain ⟨ε', hε', h'⟩ := hvar t
      refine ⟨min ε ε', lt_min hε hε', fun a b ha hb hab => ?_⟩
      rw [h' a b (ha.trans_le (min_le_right _ _)) (hb.trans_le (min_le_right _ _)) hab]
      exact (h a b (ha.trans_le (min_le_left _ _)) (hb.trans_le (min_le_left _ _)) hab).1
  have hfin : ∀ a b : ℝ, eVariationOn f (Icc a b) ≠ ⊤ := by
    intro a b
    rcases le_total a b with hab | hab
    · exact ((hle a b hab).trans_lt ENNReal.ofReal_lt_top).ne
    · exact ((eVariationOn.subsingleton f (subsingleton_Icc_of_ge hab)).trans_lt
        ENNReal.zero_lt_top).ne
  -- arc length
  let L : ℝ → ℝ := fun t => (eVariationOn f (Icc 0 t)).toReal - (eVariationOn f (Icc t 0)).toReal
  have hL : ∀ a b, a ≤ b → L b - L a = (eVariationOn f (Icc a b)).toReal := by
    have h0 : ∀ a b : ℝ, b ≤ a → (eVariationOn f (Icc a b)).toReal = 0 := fun a b hab => by
      rw [eVariationOn.subsingleton f (subsingleton_Icc_of_ge hab)]; rfl
    have hs : ∀ a b d : ℝ, a ≤ b → b ≤ d → (eVariationOn f (Icc a d)).toReal =
        (eVariationOn f (Icc a b)).toReal + (eVariationOn f (Icc b d)).toReal := by
      intro a b d hab hbd
      rw [hsplit a b d hab hbd, ENNReal.toReal_add (hfin _ _) (hfin _ _)]
    intro a b hab
    simp only [L]
    rcases le_total 0 a with ha | ha
    · rw [hs 0 a b ha hab, h0 b 0 (ha.trans hab), h0 a 0 ha]; ring
    · rcases le_total 0 b with hb | hb
      · rw [hs a 0 b ha hb, h0 b 0 hb, h0 0 a ha]; ring
      · rw [hs a b 0 hab hb, h0 0 b hb, h0 0 a ha]; ring
  have hL1 : ∀ a b, a ≤ b → c * (b - a) ≤ L b - L a := by
    intro a b hab
    rw [hL a b hab, ← ENNReal.ofReal_le_iff_le_toReal (hfin a b)]
    exact hge a b hab
  have hL2 : ∀ a b, a ≤ b → L b - L a ≤ C * (b - a) := by
    intro a b hab
    rw [hL a b hab]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC (by linarith)) (hle a b hab)
  have hmono : StrictMono L := fun a b hab => by
    have := hL1 a b hab.le
    have : 0 < c * (b - a) := mul_pos hc (by linarith)
    linarith
  have hcont : Continuous L := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hC⟩) fun a b => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]
    change _ ≤ C * _
    rcases le_total a b with hab | hab
    · have h1 := hL2 a b hab
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hmono.monotone hab]), abs_sub_comm a b,
        abs_of_nonneg (by linarith)]
      exact h1
    · have h1 := hL2 b a hab
      rw [abs_of_nonneg (by linarith [hmono.monotone hab]), abs_of_nonneg (by linarith)]
      exact h1
  have hL0 : L 0 = 0 := by simp [L]
  have hsurj : Function.Surjective L := by
    refine hcont.surjective ?_ ?_
    · refine tendsto_atTop_mono' _ (f₁ := fun t => c * t) ?_ (tendsto_id.const_mul_atTop hc)
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := hL1 0 t ht
      rw [hL0] at this; linarith
    · refine tendsto_atBot_mono' _ (f₁ := fun t => c * t) ?_ (tendsto_id.const_mul_atBot hc)
      filter_upwards [eventually_le_atBot 0] with t ht
      have := hL1 t 0 ht
      rw [hL0] at this; linarith
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective L hmono hsurj
  have he : ∀ t, L (e.symm t) = t := fun t => e.apply_symm_apply t
  refine ⟨e.symm, fun t => ?_⟩
  obtain ⟨ε, hε, h⟩ := hvar (e.symm t)
  refine ⟨c * ε, by positivity, fun t₁ t₂ h₁ h₂ h₁₂ => ?_⟩
  have hnear : ∀ s, |s - t| < c * ε → |e.symm s - e.symm t| < ε := by
    intro s hs
    have h5 : c * |e.symm s - e.symm t| ≤ |s - t| := by
      rcases le_total (e.symm s) (e.symm t) with hst | hst
      · have := hL1 _ _ hst
        rw [he, he] at this
        rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm s t]
        exact this.trans (le_abs_self _)
      · have := hL1 _ _ hst
        rw [he, he] at this
        rw [abs_of_nonneg (by linarith)]
        exact this.trans (le_abs_self _)
    exact lt_of_mul_lt_mul_left (h5.trans_lt hs) hc.le
  have h12 : e.symm t₁ ≤ e.symm t₂ := e.symm.monotone h₁₂
  rw [← h _ _ (hnear _ h₁) (hnear _ h₂) h12, ← ENNReal.ofReal_toReal (hfin _ _), ← hL _ _ h12,
    he, he]

end

/-! ### The two Finsler metrics -/

section

open Bundle Manifold Set Filter UpperHalfPlane Topology
open scoped Manifold ContDiff Topology

/-- Base point of the disc carrying the round metric. -/
private def q0 : Surf := prj UpperHalfPlane.I

/-- A bump function at the base point. -/
private def bmp : SmoothBumpFunction (𝓡 2) q0 := Classical.choice inferInstance

/-- The scale of the disc. -/
private def k0 : ℝ := 3 / bmp.rIn

private theorem k0_pos : 0 < k0 := div_pos (by norm_num) bmp.rIn_pos

/-- The domain of the chart. -/
private abbrev src : Set Surf := (chartAt E2 q0).source

/-- The scaled coordinate. -/
private def X0 (y : Surf) : E2 := k0 • (extChartAt (𝓡 2) q0 y - extChartAt (𝓡 2) q0 q0)

/-- The scaled coordinates of a tangent vector. -/
private def Xi (y : Surf) : TangentSpace (𝓡 2) y →L[ℝ] E2 :=
  k0 • (trivializationAt E2 (TangentSpace (𝓡 2)) q0).continuousLinearMapAt ℝ y

private theorem Xi_eq {y : Surf} (hy : y ∈ src) (v : TangentSpace (𝓡 2) y) :
    Xi y v = k0 • crd q0 y v := by
  have hy' : y ∈ (trivializationAt E2 (TangentSpace (𝓡 2)) q0).baseSet := by simpa using hy
  change k0 • ((trivializationAt E2 (TangentSpace (𝓡 2)) q0).continuousLinearMapAt ℝ y v) = _
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
    ite_eq_left hy']
  rfl

private theorem Xi_out {y : Surf} (hy : y ∉ src) (v : TangentSpace (𝓡 2) y) : Xi y v = 0 := by
  have hy' : y ∉ (trivializationAt E2 (TangentSpace (𝓡 2)) q0).baseSet := by simpa using hy
  change k0 • ((trivializationAt E2 (TangentSpace (𝓡 2)) q0).continuousLinearMapAt ℝ y v) = _
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
    ite_eq_right hy', smul_zero]

private theorem Xi_inj {y : Surf} (hy : y ∈ src) {v : TangentSpace (𝓡 2) y} (h : Xi y v = 0) :
    v = 0 := by
  have hy' : y ∈ (trivializationAt E2 (TangentSpace (𝓡 2)) q0).baseSet := by simpa using hy
  have h1 : (trivializationAt E2 (TangentSpace (𝓡 2)) q0).continuousLinearMapAt ℝ y v = 0 :=
    (smul_eq_zero.mp h).resolve_left k0_pos.ne'
  have h2 := Trivialization.symmL_continuousLinearMapAt (R := ℝ)
    (trivializationAt E2 (TangentSpace (𝓡 2)) q0) hy' v
  rw [← h2, h1, map_zero]

private theorem norm_sq_E2 (p : E2) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

private theorem norm_E2 (p : E2) : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
  rw [← norm_sq_E2, Real.sqrt_sq (norm_nonneg p)]

/-- The Euclidean length of a tangent vector in the preferred chart. -/
private def nE {y : Surf} (v : TangentSpace (𝓡 2) y) : ℝ := @norm E2 _ v

private theorem crd_norm {q y : Surf} (hy : y ∈ (chartAt E2 q).source) (v : TangentSpace (𝓡 2) y) :
    0 < ht q y ∧ ‖crd q y v‖ / ht q y = nE v / ht y y := by
  obtain ⟨h1, h2⟩ := crd_inner hy v v
  refine ⟨h1, ?_⟩
  have h3 := ht_self_pos y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← div_pow, ← div_pow] at h2
  exact (sq_eq_sq₀ (by positivity) (div_nonneg (norm_nonneg _) h3.le)).mp h2

/-- The conformal factor of the round metric relative to the hyperbolic one. -/
private def lam0 (y : Surf) : ℝ := 2 * k0 * ht q0 y / (1 + ‖X0 y‖ ^ 2)

/-- The conformal factor on the whole surface. -/
private def Lam (y : Surf) : ℝ := bmp y • (lam0 y - 1) + 1

private theorem Lam_pos (y : Surf) : 0 < Lam y := by
  have h1 := bmp.nonneg (x := y)
  have h2 := bmp.le_one (x := y)
  unfold Lam
  rw [smul_eq_mul]
  by_cases hy : y ∈ src
  · have h3 : 0 < lam0 y := by
      have := k0_pos
      have := (crd_inner hy (0 : E2) (0 : E2)).1
      unfold lam0; positivity
    rcases h2.eq_or_lt with h | h
    · rw [h]; linarith
    · nlinarith
  · have h3 : bmp y = 0 := by
      by_contra h
      exact hy (bmp.support_subset_source h)
    rw [h3]; norm_num

private theorem X0_contMDiffAt {y : Surf} (hy : y ∈ src) : ContMDiffAt (𝓡 2) 𝓘(ℝ, E2) ∞ X0 y := by
  have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, E2) ∞ (extChartAt (𝓡 2) q0) y := contMDiffAt_extChartAt' hy
  have h2 : ContDiff ℝ ∞ (fun p : E2 => k0 • (p - extChartAt (𝓡 2) q0 q0)) := by fun_prop
  exact h2.contMDiff.contMDiffAt.comp y h1

private theorem ht_contMDiffAt {q y : Surf} (hy : y ∈ (chartAt E2 q).source) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ht q) y := by
  have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, E2) ∞ (extChartAt (𝓡 2) q) y := contMDiffAt_extChartAt' hy
  have h2 : ContDiff ℝ ∞ (fun p : E2 => p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact h2.contMDiff.contMDiffAt.comp y h1

private theorem Lam_contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ Lam := by
  refine ContMDiff.add ?_ contMDiff_const
  refine bmp.contMDiff_smul fun y hy => ?_
  have h1 := X0_contMDiffAt hy
  have h2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => 1 + ‖X0 y‖ ^ 2) y :=
    contMDiffAt_const.add ((contDiff_norm_sq ℝ (n := ∞)).contMDiff.contMDiffAt.comp y h1)
  have h3 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => 2 * k0 * ht q0 y) y :=
    contMDiffAt_const.mul (ht_contMDiffAt hy)
  exact ((h3.div₀ h2 (by positivity)).sub contMDiffAt_const).contMDiffWithinAt

/-- The Finsler function of the first metric. -/
private def f1 (v : TangentBundle (𝓡 2) Surf) : ℝ := Lam v.1 * (nE v.2 / ht v.1 v.1)

attribute [local irreducible] crofS

/-- The Crofton seminorm as a function of the coordinates. -/
private def crofU (p : ℝ × ℝ × ℝ × ℝ) : ℝ := crofS p.1 p.2.1 p.2.2.1 p.2.2.2

/-- The coordinates on the tangent bundle. -/
private def coords (w : TangentBundle (𝓡 2) Surf) : ℝ × ℝ × ℝ × ℝ :=
  (X0 w.1 0, X0 w.1 1, k0 * (trivializationAt E2 (TangentSpace (𝓡 2)) q0 w).2 0,
    k0 * (trivializationAt E2 (TangentSpace (𝓡 2)) q0 w).2 1)

/-- The Crofton perturbation. -/
private def cr (v : TangentBundle (𝓡 2) Surf) : ℝ :=
  crofS (X0 v.1 0) (X0 v.1 1) (Xi v.1 v.2 0) (Xi v.1 v.2 1)

/-- The disc on which the first metric is round. -/
private def disc : Set Surf := {y | y ∈ src ∧ ‖X0 y‖ < 3}

private theorem f1_disc {y : Surf} (hy : y ∈ disc) (v : TangentSpace (𝓡 2) y) :
    f1 ⟨y, v⟩ = rndS (X0 y 0) (X0 y 1) (Xi y v 0) (Xi y v 1) := by
  obtain ⟨hy, hn⟩ := hy
  have hk := k0_pos
  have h1 : bmp y = 1 := by
    apply bmp.one_of_dist_le hy
    rw [dist_eq_norm]
    rw [X0, norm_smul, Real.norm_of_nonneg hk.le, k0, div_mul_eq_mul_div,
      div_lt_iff₀ bmp.rIn_pos] at hn
    linarith
  have h2 := crd_norm hy v
  have h3 := h2.1
  rw [rndS, ← norm_E2, ← norm_sq_E2, Xi_eq hy, norm_smul, Real.norm_of_nonneg hk.le]
  change Lam y * (nE v / ht y y) = _
  rw [← h2.2, Lam, h1, one_smul, sub_add_cancel, lam0]
  field_simp

/-- The closed annulus supporting the perturbation. -/
private def ann : Set Surf := {y | y ∈ src ∧ 1 / 9 ≤ ‖X0 y‖ ^ 2 ∧ ‖X0 y‖ ^ 2 ≤ 25 / 4}

private theorem ann_disc {y : Surf} (hy : y ∈ ann) : y ∈ disc :=
  ⟨hy.1, by nlinarith [hy.2.2, norm_nonneg (X0 y)]⟩

private theorem disc_ball {p : E2} (hp : ‖p‖ ≤ 3) :
    extChartAt (𝓡 2) q0 q0 + k0⁻¹ • p ∈ (extChartAt (𝓡 2) q0).target := by
  apply bmp.closedBall_subset
  refine ⟨?_, by simp⟩
  have hk := k0_pos
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
    Real.norm_of_nonneg hk.le, k0, inv_div]
  have h1 := bmp.rIn_lt_rOut
  have h2 := bmp.rIn_pos
  have : bmp.rIn / 3 * ‖p‖ ≤ bmp.rIn / 3 * 3 := by gcongr
  linarith

/-- The inverse of the scaled coordinate. -/
private def Y0 (p : E2) : Surf := (extChartAt (𝓡 2) q0).symm (extChartAt (𝓡 2) q0 q0 + k0⁻¹ • p)

private theorem Y0_src {p : E2} (hp : ‖p‖ ≤ 3) : Y0 p ∈ src := by
  have := (extChartAt (𝓡 2) q0).map_target (disc_ball hp)
  rwa [extChartAt_source] at this

private theorem X0_Y0 {p : E2} (hp : ‖p‖ ≤ 3) : X0 (Y0 p) = p := by
  rw [X0, Y0, (extChartAt (𝓡 2) q0).right_inv (disc_ball hp), add_sub_cancel_left, smul_smul,
    mul_inv_cancel₀ k0_pos.ne', one_smul]

private theorem Y0_X0 {y : Surf} (hy : y ∈ src) : Y0 (X0 y) = y := by
  rw [X0, Y0, smul_smul, inv_mul_cancel₀ k0_pos.ne', one_smul, add_sub_cancel]
  exact (extChartAt (𝓡 2) q0).left_inv (by rwa [extChartAt_source])

private theorem Y0_contMDiffAt {p : E2} (hp : ‖p‖ < 3) : ContMDiffAt 𝓘(ℝ, E2) (𝓡 2) ∞ Y0 p := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
      (fun p : E2 => extChartAt (𝓡 2) q0 q0 + k0⁻¹ • p) p := by
    apply ContDiffAt.contMDiffAt
    fun_prop
  have h2 := (contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := ∞) q0).contMDiffAt
    ((isOpen_extChartAt_target q0).mem_nhds (disc_ball hp.le))
  exact h2.comp p h1

private theorem ann_closed : IsClosed ann := by
  have h1 : ann = Y0 '' {p : E2 | 1 / 9 ≤ ‖p‖ ^ 2 ∧ ‖p‖ ^ 2 ≤ 25 / 4} := by
    ext y
    constructor
    · intro hy
      exact ⟨X0 y, hy.2, Y0_X0 hy.1⟩
    · rintro ⟨p, hp, rfl⟩
      have h3 : ‖p‖ ≤ 3 := by nlinarith [hp.2, norm_nonneg p]
      exact ⟨Y0_src h3, by rw [X0_Y0 h3]; exact hp.1, by rw [X0_Y0 h3]; exact hp.2⟩
  rw [h1]
  refine (IsCompact.image_of_continuousOn ?_ fun p hp => ?_).isClosed
  · refine (isCompact_closedBall (0 : E2) 3).of_isClosed_subset ?_ fun p hp => ?_
    · exact (isClosed_le continuous_const (continuous_norm.pow 2)).inter
        (isClosed_le (continuous_norm.pow 2) continuous_const)
    · rw [mem_closedBall_zero_iff]
      nlinarith [hp.2, norm_nonneg p]
  · have h3 : ‖p‖ < 3 := by nlinarith [hp.2, norm_nonneg p]
    exact (Y0_contMDiffAt h3).continuousAt.continuousWithinAt

private theorem cr_out {y : Surf} (hy : y ∉ ann) (v : TangentSpace (𝓡 2) y) : cr ⟨y, v⟩ = 0 := by
  by_cases hs : y ∈ src
  · apply crofS_zero
    rw [← norm_sq_E2]
    exact fun h => hy ⟨hs, h.1.le, h.2.le⟩
  · change crofS _ _ (Xi y v 0) (Xi y v 1) = 0
    rw [Xi_out hs]
    exact crofS_vec_zero _ _

private theorem cr_nonneg (v : TangentBundle (𝓡 2) Surf) : 0 ≤ cr v := crofS_nonneg _ _ _ _

private theorem cr_smul (y : Surf) (v : TangentSpace (𝓡 2) y) (c : ℝ) :
    cr ⟨y, c • v⟩ = |c| * cr ⟨y, v⟩ := by
  change crofS _ _ (Xi y (c • v) 0) (Xi y (c • v) 1) = _
  rw [map_smul]
  exact crofS_smul _ _ _ _ c

private theorem cr_add_le (y : Surf) (v w : TangentSpace (𝓡 2) y) :
    cr ⟨y, v + w⟩ ≤ cr ⟨y, v⟩ + cr ⟨y, w⟩ := by
  change crofS _ _ (Xi y (v + w) 0) (Xi y (v + w) 1) ≤ _
  rw [map_add]
  exact crofS_add_le _ _ _ _ _ _

private theorem f1_smul (y : Surf) (v : TangentSpace (𝓡 2) y) (c : ℝ) :
    f1 ⟨y, c • v⟩ = |c| * f1 ⟨y, v⟩ := by
  change Lam y * (@norm E2 _ (c • v) / ht y y) = |c| * (Lam y * (@norm E2 _ v / ht y y))
  have : @norm E2 _ (c • v) = |c| * @norm E2 _ v := norm_smul c (show E2 from v)
  rw [this]; ring

private theorem cr_le (v : TangentBundle (𝓡 2) Surf) : cr v ≤ 32 * f1 v := by
  obtain ⟨y, v⟩ := v
  by_cases hy : y ∈ ann ∧ 1 / 9 < ‖X0 y‖ ^ 2 ∧ ‖X0 y‖ ^ 2 < 25 / 4
  · rw [f1_disc (ann_disc hy.1)]
    apply crofS_le <;> rw [← norm_sq_E2]
    · exact hy.2.1
    · exact hy.2.2
  · have h0 : cr ⟨y, v⟩ = 0 := by
      by_cases ha : y ∈ ann
      · apply crofS_zero
        rw [← norm_sq_E2]
        exact fun h => hy ⟨ha, h⟩
      · exact cr_out ha v
    rw [h0]
    have := Lam_pos y
    have := ht_self_pos y
    have : 0 ≤ nE v := @norm_nonneg E2 _ v
    change 0 ≤ 32 * (Lam y * (nE v / ht y y))
    positivity

/-- Coordinates of the tangent bundle are smooth. -/
private theorem crd_contMDiffAt {q : Surf} {v : TangentBundle (𝓡 2) Surf}
    (hv : v.1 ∈ (chartAt E2 q).source) :
    ContMDiffAt (𝓡 2).tangent 𝓘(ℝ, E2) ∞
      (fun w : TangentBundle (𝓡 2) Surf => (trivializationAt E2 (TangentSpace (𝓡 2)) q w).2) v := by
  have h1 : ContMDiffAt (𝓡 2).tangent (𝓡 2).tangent ∞ (fun w : TangentBundle (𝓡 2) Surf => w) v :=
    contMDiffAt_id
  exact ((Trivialization.contMDiffAt_iff (e := trivializationAt E2 (TangentSpace (𝓡 2)) q)
    (f := fun w : TangentBundle (𝓡 2) Surf => w) (x₀ := v)
    ((Trivialization.mem_source _).mpr hv)).mp h1).2

private theorem proj_contMDiff :
    ContMDiff (𝓡 2).tangent (𝓡 2) ∞ (fun w : TangentBundle (𝓡 2) Surf => w.1) :=
  contMDiff_proj (TangentSpace (𝓡 2) : Surf → Type)

private theorem f1_near (v : TangentBundle (𝓡 2) Surf) : f1 =ᶠ[𝓝 v] fun w =>
    Lam w.1 * (‖(trivializationAt E2 (TangentSpace (𝓡 2)) v.1 w).2‖ / ht v.1 w.1) := by
  have h1 : ∀ᶠ w : TangentBundle (𝓡 2) Surf in 𝓝 v, w.1 ∈ (chartAt E2 v.1).source :=
    proj_contMDiff.continuous.continuousAt.eventually_mem
      ((chartAt E2 v.1).open_source.mem_nhds (mem_chart_source E2 v.1))
  filter_upwards [h1] with w hw
  exact congrArg (Lam w.1 * ·) (crd_norm hw w.2).2.symm

private theorem f1_continuous : Continuous f1 := by
  rw [continuous_iff_continuousAt]
  intro v
  refine ContinuousAt.congr ?_ (f1_near v).symm
  have hs := mem_chart_source E2 v.1
  exact (Lam_contMDiff.continuous.comp proj_contMDiff.continuous).continuousAt.mul
    (((crd_contMDiffAt hs).continuousAt.norm).div
      (ContinuousAt.comp (f := fun w : TangentBundle (𝓡 2) Surf => w.1)
        (ht_contMDiffAt hs).continuousAt proj_contMDiff.continuous.continuousAt)
      (ht_self_pos v.1).ne')

private theorem crd_self (v : TangentBundle (𝓡 2) Surf) :
    (trivializationAt E2 (TangentSpace (𝓡 2)) v.1 v).2 = v.2 :=
  tangentCoordChange_self (I := 𝓡 2) (x := v.1) (z := v.1) (mem_extChartAt_source v.1)

private theorem f1_contMDiffAt {v : TangentBundle (𝓡 2) Surf} (hv : v.2 ≠ 0) :
    ContMDiffAt (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞ f1 v := by
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (f1_near v)
  have hs := mem_chart_source E2 v.1
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun p : E2 => ‖p‖)
      (trivializationAt E2 (TangentSpace (𝓡 2)) v.1 v).2 := by
    rw [crd_self]
    exact (contDiffAt_norm ℝ hv).contMDiffAt
  have h2 := h1.comp v (crd_contMDiffAt hs)
  have h3 := (ht_contMDiffAt hs).comp v proj_contMDiff.contMDiffAt
  exact (Lam_contMDiff.comp proj_contMDiff).contMDiffAt.mul (h2.div₀ h3 (ht_self_pos v.1).ne')

private theorem cr_near {v : TangentBundle (𝓡 2) Surf} (hv : v.1 ∈ src) :
    cr =ᶠ[𝓝 v] crofU ∘ coords := by
  have h1 : ∀ᶠ w : TangentBundle (𝓡 2) Surf in 𝓝 v, w.1 ∈ src :=
    proj_contMDiff.continuous.continuousAt.eventually_mem
      ((chartAt E2 q0).open_source.mem_nhds hv)
  filter_upwards [h1] with w hw
  unfold cr
  rw [Xi_eq hw]
  rfl

private theorem coords_contMDiffAt {v : TangentBundle (𝓡 2) Surf} (hv : v.1 ∈ src) :
    ContMDiffAt (𝓡 2).tangent 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ∞ coords v := by
  have h1 := (X0_contMDiffAt hv).comp v proj_contMDiff.contMDiffAt
  have h2 := crd_contMDiffAt hv
  have h3 : ContDiff ℝ ∞ (fun p : E2 × E2 => (p.1 0, p.1 1, k0 * p.2 0, k0 * p.2 1)) := by
    have e (i : Fin 2) : ContDiff ℝ ∞ (fun p : E2 => p i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact ((e 0).comp contDiff_fst).prodMk (((e 1).comp contDiff_fst).prodMk
      ((contDiff_const.mul ((e 0).comp contDiff_snd)).prodMk
        (contDiff_const.mul ((e 1).comp contDiff_snd))))
  exact h3.contMDiff.contMDiffAt.comp v (h1.prodMk_space h2)

private theorem cr_zero_near {v : TangentBundle (𝓡 2) Surf} (hv : v.1 ∉ ann) :
    cr =ᶠ[𝓝 v] fun _ => 0 := by
  have h1 : ∀ᶠ w : TangentBundle (𝓡 2) Surf in 𝓝 v, w.1 ∈ annᶜ :=
    proj_contMDiff.continuous.continuousAt.eventually_mem (ann_closed.isOpen_compl.mem_nhds hv)
  filter_upwards [h1] with w hw
  exact cr_out hw w.2

private theorem ann_pos {y : Surf} (hy : y ∈ ann) : 0 < X0 y 0 ^ 2 + X0 y 1 ^ 2 := by
  rw [← norm_sq_E2]; linarith [hy.2.1]

private theorem cr_continuous : Continuous cr := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v.1 ∈ ann
  · refine ContinuousAt.congr ?_ (cr_near hv.1).symm
    have h1 : ContinuousAt crofU (coords v) := crofS_continuousAt (ann_pos hv)
    exact h1.comp (coords_contMDiffAt hv.1).continuousAt
  · exact continuousAt_const.congr (cr_zero_near hv).symm

private theorem E2_ne {p : E2} (h : p ≠ 0) : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  apply h
  ext i
  fin_cases i
  · exact hcon.1
  · exact hcon.2

private theorem cr_contMDiffAt {v : TangentBundle (𝓡 2) Surf} (hv0 : v.2 ≠ 0) :
    ContMDiffAt (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞ cr v := by
  by_cases hv : v.1 ∈ ann
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ (cr_near hv.1)
    have h1 : Xi v.1 v.2 ≠ 0 := fun h => hv0 (Xi_inj hv.1 h)
    rw [Xi_eq hv.1] at h1
    have h2 : k0 * (trivializationAt E2 (TangentSpace (𝓡 2)) q0 v).2 0 ≠ 0 ∨
        k0 * (trivializationAt E2 (TangentSpace (𝓡 2)) q0 v).2 1 ≠ 0 := E2_ne h1
    have h3 : ContDiffAt ℝ ∞ crofU (coords v) := crofS_contDiffAt (ann_pos hv) h2
    exact h3.contMDiffAt.comp v (coords_contMDiffAt hv.1)
  · exact contMDiffAt_const.congr_of_eventuallyEq (cr_zero_near hv)

private theorem fib_hess (y : Surf) (H : E2 → ℝ) {v w : E2} (hv : v ≠ 0) (hw : w ≠ 0)
    (hH : ContDiffAt ℝ 2 H v) (hc : ConvexOn ℝ univ H)
    (h0 : ∀ u, 0 ≤ H u) (hh : ∀ (c : ℝ) (u : E2), 0 < c → H (c • u) = c * H u) :
    0 < fderiv ℝ (fderiv ℝ fun u : E2 => (f1 ⟨y, u⟩ + H u) ^ 2) v w w := by
  have h1 : (fun u : E2 => (f1 ⟨y, u⟩ + H u) ^ 2) =
      fun u => (Lam y / ht y y * ‖u‖ + H u) ^ 2 := by
    funext u
    change (Lam y * (‖u‖ / ht y y) + H u) ^ 2 = _
    ring
  rw [h1]
  exact hess_norm_add (div_pos (Lam_pos y) (ht_self_pos y)) hv hw hH hc h0 hh

private theorem f1_pos (v : TangentBundle (𝓡 2) Surf) (hv : v.2 ≠ 0) : 0 < f1 v := by
  have h1 : 0 < nE v.2 := @norm_pos_iff E2 _ v.2 |>.mpr hv
  exact mul_pos (Lam_pos _) (div_pos h1 (ht_self_pos _))

/-- The first Finsler metric. -/
private def F1 : FinslerMetric (𝓡 2) Surf where
  toFun := f1
  continuous_toFun := f1_continuous
  contMDiffOn_toFun _ hv := (f1_contMDiffAt hv).contMDiffWithinAt
  pos := f1_pos
  homogeneous x v c hc := by rw [f1_smul, abs_of_pos hc]
  hessian_pos x v w hv hw := by
    have := fib_hess x (fun _ => 0) hv hw contDiffAt_const (convexOn_const 0 convex_univ)
      (fun _ => le_rfl) (fun _ _ _ => by simp)
    simpa using this

private theorem crS_convex (y : Surf) : ConvexOn ℝ univ fun u : E2 => cr ⟨y, u⟩ := by
  refine ⟨convex_univ, fun a _ b _ p q hp hq _ => ?_⟩
  have h1 := cr_add_le y (p • a) (q • b)
  refine h1.trans (le_of_eq ?_)
  have h2 := cr_smul y a p
  have h3 := cr_smul y b q
  rw [abs_of_nonneg hp] at h2
  rw [abs_of_nonneg hq] at h3
  exact congrArg₂ (· + ·) h2 h3

private theorem crS_contDiffAt (y : Surf) {v : E2} (hv0 : v ≠ 0) :
    ContDiffAt ℝ 2 (fun u : E2 => cr ⟨y, u⟩) v := by
  by_cases hv : y ∈ ann
  · have h1 : Xi y v ≠ 0 := fun h => hv0 (Xi_inj hv.1 h)
    let L : E2 →L[ℝ] E2 := Xi y
    have e (i : Fin 2) : ContDiff ℝ ∞ (fun p : E2 => L p i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp L.contDiff
    let c : E2 → ℝ × ℝ × ℝ × ℝ := fun u => (X0 y 0, X0 y 1, L u 0, L u 1)
    have h3 : ContDiff ℝ ∞ c :=
      contDiff_const.prodMk (contDiff_const.prodMk ((e 0).prodMk (e 1)))
    have h2 : ContDiffAt ℝ ∞ crofU (c v) := crofS_contDiffAt (ann_pos hv) (E2_ne h1)
    have h4 : (fun u : E2 => cr ⟨y, u⟩) = crofU ∘ c := rfl
    rw [h4]
    exact (h2.comp v h3.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  · have : (fun u : E2 => cr ⟨y, u⟩) = fun _ => 0 := funext fun u => cr_out hv u
    rw [this]; exact contDiffAt_const

/-- The second Finsler metric. -/
private def F2 : FinslerMetric (𝓡 2) Surf where
  toFun v := f1 v + cr v
  continuous_toFun := f1_continuous.add cr_continuous
  contMDiffOn_toFun _ hv := ((f1_contMDiffAt hv).add (cr_contMDiffAt hv)).contMDiffWithinAt
  pos v hv := add_pos_of_pos_of_nonneg (f1_pos v hv) (cr_nonneg v)
  homogeneous x v c hc := by rw [f1_smul, cr_smul, abs_of_pos hc, mul_add]
  hessian_pos x v w hv hw := fib_hess x (fun u : E2 => cr ⟨x, u⟩) hv hw (crS_contDiffAt x hv)
    (crS_convex x) (fun _ => cr_nonneg _) (fun c u hc => by
      have := cr_smul x u c
      rwa [abs_of_pos hc] at this)

private theorem F1_apply (v : TangentBundle (𝓡 2) Surf) : F1 v = f1 v := rfl

private theorem F2_apply (v : TangentBundle (𝓡 2) Surf) : F2 v = f1 v + cr v := rfl

private theorem F1_rev : F1.IsReversible := fun v => by
  have := f1_smul v.1 v.2 (-1)
  rw [neg_one_smul, abs_neg, abs_one, one_mul] at this
  exact this

private theorem F2_rev : F2.IsReversible := fun v => by
  have h1 := f1_smul v.1 v.2 (-1)
  have h2 := cr_smul v.1 v.2 (-1)
  rw [neg_one_smul] at h1 h2
  change f1 ⟨v.1, -v.2⟩ + cr ⟨v.1, -v.2⟩ = f1 v + cr v
  rw [h1, h2, abs_neg, abs_one, one_mul, one_mul]

private theorem F1_le (v : TangentBundle (𝓡 2) Surf) : F1 v ≤ 1 * F2 v := by
  rw [F1_apply, F2_apply, one_mul]; linarith [cr_nonneg v]

private theorem F2_le (v : TangentBundle (𝓡 2) Surf) : F2 v ≤ 33 * F1 v := by
  rw [F1_apply, F2_apply]; linarith [cr_le v]

/-- The hyperbolic norm is controlled by the first metric. -/
private theorem hyp_le : ∃ K : ℝ, 0 < K ∧ ∀ (y : Surf) (v : TangentSpace (𝓡 2) y),
    √(hypForm y v v) ≤ K * F1 ⟨y, v⟩ := by
  obtain ⟨y0, -, hy0⟩ := isCompact_univ.exists_isMinOn ⟨q0, trivial⟩
    Lam_contMDiff.continuous.continuousOn
  refine ⟨(Lam y0)⁻¹, inv_pos.mpr (Lam_pos y0), fun y v => ?_⟩
  have h1 : Lam y0 ≤ Lam y := hy0 (mem_univ y)
  have h2 := ht_self_pos y
  have h3 : √(hypForm y v v) = nE v / ht y y := by
    rw [hypForm_apply, real_inner_self_eq_norm_sq, ← div_pow, Real.sqrt_sq]
    · rfl
    · exact div_nonneg (norm_nonneg _) h2.le
  rw [h3]
  change _ ≤ (Lam y0)⁻¹ * (Lam y * (nE v / ht y y))
  rw [← mul_assoc]
  refine le_mul_of_one_le_left (div_nonneg (norm_nonneg _) h2.le) ?_
  rw [inv_mul_eq_div, one_le_div (Lam_pos y0)]
  exact h1

end

/-! ### Local calibration of the two distances -/

section

open Bundle Manifold Set Filter UpperHalfPlane Topology
open scoped Manifold ContDiff Topology ENNReal

/-- Derivative of the scaled coordinate along a path. -/
private theorem X0_deriv {γ : ℝ → Surf} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ t)
    (hs : γ t ∈ src) :
    HasDerivAt (fun t => X0 (γ t)) (Xi (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ))) t := by
  have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, E2) (extChartAt (𝓡 2) q0) (γ t)
      ((trivializationAt E2 (TangentSpace (𝓡 2)) q0).continuousLinearMapAt ℝ (γ t)) := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hs]
    exact (mdifferentiableAt_extChartAt hs).hasMFDerivAt
  let L : ℝ →L[ℝ] E2 := ((trivializationAt E2 (TangentSpace (𝓡 2)) q0).continuousLinearMapAt ℝ
    (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t)
  have h2 : HasFDerivAt (fun t : ℝ => (extChartAt (𝓡 2) q0 (γ t) : E2)) L t :=
    hasMFDerivAt_iff_hasFDerivAt.mp (h1.comp t hγ.hasMFDerivAt)
  have h3 : HasDerivAt (fun t : ℝ => (extChartAt (𝓡 2) q0 (γ t) : E2)) (L 1) t := h2.hasDerivAt
  have h4 : HasFDerivAt (fun p : E2 => k0 • (p - extChartAt (𝓡 2) q0 q0))
      (k0 • ContinuousLinearMap.id ℝ E2) (extChartAt (𝓡 2) q0 (γ t)) :=
    ((hasFDerivAt_id _).sub_const _).const_smul k0
  have h5 : HasDerivAt ((fun p : E2 => k0 • (p - extChartAt (𝓡 2) q0 q0)) ∘
      fun t : ℝ => (extChartAt (𝓡 2) q0 (γ t) : E2)) ((k0 • ContinuousLinearMap.id ℝ E2) (L 1)) t :=
    HasFDerivAt.comp_hasDerivAt t h4 h3
  exact h5

/-- The first metric controls the hyperbolic norm, so short paths stay close to their origin. -/
private theorem stay {p : Surf} {U : Set Surf} (hU : U ∈ 𝓝 p) : ∃ V ∈ 𝓝 p, ∃ ε : ℝ≥0∞, 0 < ε ∧
    ∀ γ : ℝ → Surf, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 γ → γ 0 ∈ V → flen F1 γ 0 1 < ε →
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := by
  let instHyp : RiemannianBundle (fun x : Surf ↦ TangentSpace (𝓡 2) x) :=
    ⟨hypMetric.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E2 (fun x : Surf ↦ TangentSpace (𝓡 2) x) :=
    ⟨⟨hypMetric.inner, hypMetric.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  obtain ⟨K, hK, h⟩ := hyp_le
  refine short_stay F1 hK (fun x v => ?_) hU
  refine le_trans (le_of_eq ?_) (h x v)
  rw [@norm_eq_sqrt_real_inner]
  congr 1
  exact ContMDiffRiemannianMetric.ofContMDiffPairing_inner_apply _ _ _ _ _ _ _

/-- The part of the disc on which the gnomonic coordinates are defined. -/
private def hd (e : ℝ × ℝ) : Set Surf := {y | y ∈ disc ∧ 0 < rA e (X0 y)}

/-- Gnomonic coordinates on the surface. -/
private def psi (e : ℝ × ℝ) (y : Surf) : ℝ × ℝ := gno e (X0 y)

private theorem f1_hd {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) {y : Surf} (hy : y ∈ hd e)
    (v : TangentSpace (𝓡 2) y) : f1 ⟨y, v⟩ = rndA (psi e y).1 (psi e y).2
      (dX (rA e (X0 y)) (rB e (X0 y)) (rA e (Xi y v)) (rB e (Xi y v)))
      (dY (rA e (X0 y)) (rB e (X0 y)) (rA e (Xi y v)) (rB e (Xi y v))) := by
  rw [f1_disc hy.1, ← rnd_rot he, ← rnd_transfer hy.2]
  rfl

private theorem cr_hd {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) {y : Surf} (hy : y ∈ hd e)
    (v : TangentSpace (𝓡 2) y) : cr ⟨y, v⟩ = crofA (psi e y).1 (psi e y).2
      (dX (rA e (X0 y)) (rB e (X0 y)) (rA e (Xi y v)) (rB e (Xi y v)))
      (dY (rA e (X0 y)) (rB e (X0 y)) (rA e (Xi y v)) (rB e (Xi y v))) := by
  change crofS (X0 y 0) (X0 y 1) (Xi y v 0) (Xi y v 1) = _
  rw [← crof_rot he, ← crof_transfer hy.2]
  rfl

/-- Lower bound for the lengths of paths in the gnomonic domain. -/
private theorem lower {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) {γ : ℝ → Surf}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 γ) (hs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ hd e) {d : ℝ × ℝ}
    (hd0 : d ≠ 0) :
    ENNReal.ofReal (cR d (psi e (γ 1)) - cR d (psi e (γ 0))) ≤ flen F1 γ 0 1 ∧
    ENNReal.ofReal (cG d (psi e (γ 1)) - cG d (psi e (γ 0))) ≤ flen F2 γ 0 1 := by
  have hd' := pair_ne hd0
  have hX : ∀ t ∈ Icc (0 : ℝ) 1, _ := fun t ht =>
    gno_deriv (e := e) (X0_deriv (hγ.mdifferentiableAt one_ne_zero) (hs t ht).1.1) (hs t ht).2
  constructor
  · refine calib_le F1 hγ (g := fun t => cR d (psi e (γ t)))
      (fun t ht => calR_hasDerivAt hd' (hX t ht).1 (hX t ht).2) fun t ht => ?_
    rw [F1_apply, f1_hd he (hs t ht)]
    exact dcalR_le hd' _ _ _ _
  · refine calib_le F2 hγ (g := fun t => cG d (psi e (γ t)))
      (fun t ht => (calR_hasDerivAt hd' (hX t ht).1 (hX t ht).2).add
        (calC_hasDerivAt d.1 d.2 (hX t ht).1 (hX t ht).2)) fun t ht => ?_
    rw [F2_apply, f1_hd he (hs t ht), cr_hd he (hs t ht)]
    exact add_le_add (dcalR_le hd' _ _ _ _) (dcalC_le _ _ _ _ _ _)

/-- Straight segments in gnomonic coordinates realize the calibrations. -/
private theorem upper {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) {d a : ℝ × ℝ} {c : ℝ} (hd0 : d ≠ 0)
    (hc : 0 ≤ c) (hs : ∀ t ∈ Icc (0 : ℝ) 1, ‖ung e (a + t • (c • d))‖ < 3) :
    F1.edist (Y0 (ung e a)) (Y0 (ung e (a + c • d))) ≤ ENNReal.ofReal (cR d (a + c • d) - cR d a) ∧
    F2.edist (Y0 (ung e a)) (Y0 (ung e (a + c • d))) ≤
      ENNReal.ofReal (cG d (a + c • d) - cG d a) := by
  have hd' := pair_ne hd0
  let l : ℝ → ℝ × ℝ := fun t => a + t • (c • d)
  let σ : ℝ → Surf := fun t => Y0 (ung e (l t))
  have hl : ContDiff ℝ ∞ l := by fun_prop
  have hσ : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ σ t := fun t ht =>
    ContMDiffAt.comp (g := Y0) (f := ung e ∘ l) t (Y0_contMDiffAt (hs t ht))
      ((ung_contDiff e).comp hl).contMDiff.contMDiffAt
  have hX0 : ∀ t ∈ Icc (0 : ℝ) 1, X0 (σ t) = ung e (l t) := fun t ht => X0_Y0 (hs t ht).le
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ hd e := fun t ht => by
    refine ⟨⟨Y0_src (hs t ht).le, ?_⟩, ?_⟩
    · rw [hX0 t ht]; exact hs t ht
    · rw [hX0 t ht, rA_ung he]; exact one_div_pos.mpr (gT_pos _)
  have hpsi : ∀ t ∈ Icc (0 : ℝ) 1, psi e (σ t) = l t := fun t ht => by
    rw [psi, hX0 t ht, gno_ung he]
  have hev : ∀ t ∈ Icc (0 : ℝ) 1, (fun s => psi e (σ s)) =ᶠ[𝓝 t] l := fun t ht => by
    have hcont : ContinuousAt (fun s => ‖ung e (l s)‖) t :=
      ((ung_contDiff e).comp hl).continuous.norm.continuousAt
    filter_upwards [hcont.eventually_lt_const (hs t ht)] with s hs'
    change gno e (X0 (Y0 (ung e (l s)))) = l s
    rw [X0_Y0 hs'.le, gno_ung he]
  have hli : ∀ t : ℝ, HasDerivAt (fun t => (l t).1) (c * d.1) t ∧
      HasDerivAt (fun t => (l t).2) (c * d.2) t := fun t => line_deriv a (c * d.1, c * d.2) t
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1,
      dX (rA e (X0 (σ t))) (rB e (X0 (σ t)))
        (rA e (Xi (σ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t (1 : ℝ))))
        (rB e (Xi (σ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t (1 : ℝ)))) = c * d.1 ∧
      dY (rA e (X0 (σ t))) (rB e (X0 (σ t)))
        (rA e (Xi (σ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t (1 : ℝ))))
        (rB e (Xi (σ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t (1 : ℝ)))) = c * d.2 := fun t ht => by
    obtain ⟨h1, h2⟩ := gno_deriv (e := e)
      (X0_deriv ((hσ t ht).mdifferentiableAt (by simp)) (hmem t ht).1.1) (hmem t ht).2
    exact ⟨h1.unique ((hli t).1.congr_of_eventuallyEq ((hev t ht).fun_comp Prod.fst)),
      h2.unique ((hli t).2.congr_of_eventuallyEq ((hev t ht).fun_comp Prod.snd))⟩
  have hσ1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) 1 σ (Icc 0 1) := fun t ht =>
    ((hσ t ht).of_le (by simp)).contMDiffWithinAt
  have e0 : l 0 = a := by simp [l]
  have e1 : l 1 = a + c • d := by simp [l]
  have hF1 : ∀ t ∈ Icc (0 : ℝ) 1, F1 ⟨σ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t (1 : ℝ)⟩ =
      dcalR d.1 d.2 (l t).1 (l t).2 (c * d.1) (c * d.2) := fun t ht => by
    rw [F1_apply, f1_hd he (hmem t ht), (hvel t ht).1, (hvel t ht).2, hpsi t ht,
      dcalR_self hd' _ _ hc]
  have hF2 : ∀ t ∈ Icc (0 : ℝ) 1, F2 ⟨σ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t (1 : ℝ)⟩ =
      dcalR d.1 d.2 (l t).1 (l t).2 (c * d.1) (c * d.2) +
        dcalC d.1 d.2 (l t).1 (l t).2 (c * d.1) (c * d.2) := fun t ht => by
    rw [F2_apply, f1_hd he (hmem t ht), cr_hd he (hmem t ht), (hvel t ht).1, (hvel t ht).2,
      hpsi t ht, dcalR_self hd' _ _ hc, dcalC_self _ _ _ _ hc]
  constructor
  · have h1 := edist_le_flen F1 F1_rev hσ1 zero_le_one
    rw [calib_eq F1 (g := fun t => cR d (l t))
      (fun t _ => calR_hasDerivAt hd' (hli t).1 (hli t).2) hF1] at h1
    simpa only [σ, e0, e1] using h1
  · have h1 := edist_le_flen F2 F2_rev hσ1 zero_le_one
    rw [calib_eq F2 (g := fun t => cG d (l t))
      (fun t _ => (calR_hasDerivAt hd' (hli t).1 (hli t).2).add
        (calC_hasDerivAt d.1 d.2 (hli t).1 (hli t).2)) hF2] at h1
    simpa only [σ, e0, e1] using h1

end

/-! ### Comparison of the geodesics and the refutation -/

section

open Bundle Manifold Set Filter UpperHalfPlane Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

private theorem d1_le (x y : Surf) : F1.edist x y ≤ F2.edist x y := by
  have := fedist_mono F1_rev F2_rev one_pos F1_le x y
  rwa [ENNReal.ofReal_one, one_mul] at this

private theorem d2_le (x y : Surf) : F2.edist x y ≤ ENNReal.ofReal 33 * F1.edist x y :=
  fedist_mono F2_rev F1_rev (by norm_num) F2_le x y

private theorem flen_le (γ : ℝ → Surf) : flen F1 γ 0 1 ≤ flen F2 γ 0 1 := by
  have := flen_mono (F := F1) (G := F2) (γ := γ) (a := 0) (b := 1) zero_le_one fun t _ => F1_le _
  rwa [ENNReal.ofReal_one, one_mul] at this

/-- Points at small distance are close for the topology. -/
private theorem near_of_dist {p : Surf} {U : Set Surf} (hU : U ∈ 𝓝 p) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ y, F1.edist p y < ε → y ∈ U := by
  obtain ⟨V, hV, ε, hε, h⟩ := stay hU
  refine ⟨ε, hε, fun y hy => ?_⟩
  obtain ⟨γ, h0, h1, h2, h3⟩ := exists_flen_lt F1 F1_rev hy
  have := h γ h2 (by rw [h0]; exact mem_of_mem_nhds hV) h3 1 ⟨zero_le_one, le_rfl⟩
  rwa [h1] at this

/-- Off the annulus both distances agree locally. -/
private theorem local_far {p : Surf} (hp : p ∉ ann) : ∃ V ∈ 𝓝 p, ∃ ε : ℝ≥0∞, 0 < ε ∧
    ∀ x ∈ V, ∀ y, F1.edist x y < ε → F2.edist x y = F1.edist x y := by
  obtain ⟨V, hV, ε, hε, h⟩ := stay (ann_closed.isOpen_compl.mem_nhds hp)
  refine ⟨V, hV, ε, hε, fun x hx y hy => le_antisymm ?_ (d1_le x y)⟩
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨γ, h0, h1, h2, h3⟩ := exists_flen_lt F1 F1_rev (lt_min hr hy)
  have hst := h γ h2 (by rw [h0]; exact hx) (h3.trans_le (min_le_right _ _))
  have h4 := edist_le_flen F2 F2_rev (γ := γ) (a := 0) (b := 1) h2.contMDiffOn zero_le_one
  rw [h0, h1] at h4
  have h5 := flen_mono (F := F2) (G := F1) (γ := γ) (a := 0) (b := 1) zero_le_one fun t ht => by
    rw [one_mul, F2_apply, F1_apply, cr_out (hst t ht), add_zero]
  rw [ENNReal.ofReal_one, one_mul] at h5
  exact (h4.trans h5).trans_lt (h3.trans_le (min_le_left _ _))

/-- Near points of the annulus the distances are given by the calibrations. -/
private theorem local_near {p : Surf} (hp : p ∈ disc) (hp0 : X0 p ≠ 0) :
    ∃ e : ℝ × ℝ, ∃ V ∈ 𝓝 p, ∃ ε : ℝ≥0∞, 0 < ε ∧
      (∀ x ∈ V, ∀ y ∈ V, F1.edist x y < ε → ∀ d : ℝ × ℝ, d ≠ 0 →
        ENNReal.ofReal (cR d (psi e y) - cR d (psi e x)) ≤ F1.edist x y ∧
        ENNReal.ofReal (cG d (psi e y) - cG d (psi e x)) ≤ F2.edist x y) ∧
      (∀ x ∈ V, ∀ y ∈ V, ∀ d : ℝ × ℝ, d ≠ 0 → ∀ c : ℝ, 0 ≤ c → psi e y - psi e x = c • d →
        F1.edist x y ≤ ENNReal.ofReal (cR d (psi e y) - cR d (psi e x)) ∧
        F2.edist x y ≤ ENNReal.ofReal (cG d (psi e y) - cG d (psi e x))) ∧
      (∀ x ∈ V, ∀ y ∈ V, psi e x = psi e y → x = y) := by
  set n := ‖X0 p‖ with hn
  have hn0 : 0 < n := norm_pos_iff.mpr hp0
  have hn2 : n ^ 2 = X0 p 0 ^ 2 + X0 p 1 ^ 2 := norm_sq_E2 _
  let e : ℝ × ℝ := (X0 p 0 / n, X0 p 1 / n)
  have he : e.1 ^ 2 + e.2 ^ 2 = 1 := by
    simp only [e]
    rw [div_pow, div_pow, ← add_div, ← hn2, div_self (by positivity)]
  have hAp : 0 < rA e (X0 p) := by
    have : rA e (X0 p) = n := by
      simp only [rA, e]
      field_simp
      linarith
    rw [this]; exact hn0
  -- the gnomonic coordinates near the base point
  have hXc : ContinuousAt X0 p := (X0_contMDiffAt hp.1).continuousAt
  have hc (i : Fin 2) : Continuous fun q : E2 => q i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hAc : Continuous (rA e) := ((hc 0).mul continuous_const).add ((hc 1).mul continuous_const)
  have hBc : Continuous (rB e) := ((hc 1).mul continuous_const).sub ((hc 0).mul continuous_const)
  have hgc : ContinuousAt (gno e) (X0 p) := by
    refine ContinuousAt.prodMk (hBc.continuousAt.div hAc.continuousAt hAp.ne') ?_
    exact (((hAc.pow 2).add (hBc.pow 2)).sub continuous_const).continuousAt.div
      (continuous_const.mul hAc).continuousAt (mul_ne_zero two_ne_zero hAp.ne')
  have hpc : ContinuousAt (psi e) p := hgc.comp hXc
  have hopen : {w : ℝ × ℝ | ‖ung e w‖ < 3} ∈ 𝓝 (psi e p) := by
    refine (isOpen_lt (ung_contDiff e).continuous.norm continuous_const).mem_nhds ?_
    change ‖ung e (gno e (X0 p))‖ < 3
    rw [ung_gno he hAp]; exact hp.2
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hopen
  have hdisc : disc ∈ 𝓝 p := by
    filter_upwards [(chartAt E2 q0).open_source.mem_nhds hp.1,
      hXc.norm.eventually_lt_const hp.2] with y h1 h2 using ⟨h1, h2⟩
  have hU : {y | y ∈ hd e ∧ psi e y ∈ Metric.ball (psi e p) r} ∈ 𝓝 p := by
    filter_upwards [hdisc, (hAc.continuousAt.comp hXc).eventually_const_lt hAp,
      hpc.eventually_mem (Metric.ball_mem_nhds _ hr)] with y h1 h2 h3 using ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨V, hV, ε, hε, h⟩ := stay hU
  have hback : ∀ y ∈ hd e, Y0 (ung e (psi e y)) = y := fun y hy => by
    rw [psi, ung_gno he hy.2, Y0_X0 hy.1.1]
  refine ⟨e, _, inter_mem hV hU, ε / ENNReal.ofReal 33,
    ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top, ?_, ?_, ?_⟩
  · intro x hx y hy hxy d hd0
    have h33 : ENNReal.ofReal 33 ≠ 0 := by simp
    have hd2 : F2.edist x y < ε := by
      refine (d2_le x y).trans_lt ?_
      rw [mul_comm]
      exact (ENNReal.lt_div_iff_mul_lt (Or.inl h33) (Or.inl ENNReal.ofReal_ne_top)).mp hxy
    have hd1 : F1.edist x y < ε := (d1_le x y).trans_lt hd2
    constructor
    · refine le_of_forall_gt fun s hs => ?_
      obtain ⟨γ, h0, h1, h2, h3⟩ := exists_flen_lt F1 F1_rev (lt_min hs hd1)
      have hst := h γ h2 (by rw [h0]; exact hx.1) (h3.trans_le (min_le_right _ _))
      have h4 := (lower he h2 (fun t ht => (hst t ht).1) hd0).1
      rw [h0, h1] at h4
      exact h4.trans_lt (h3.trans_le (min_le_left _ _))
    · refine le_of_forall_gt fun s hs => ?_
      obtain ⟨γ, h0, h1, h2, h3⟩ := exists_flen_lt F2 F2_rev (lt_min hs hd2)
      have hst := h γ h2 (by rw [h0]; exact hx.1)
        ((flen_le γ).trans_lt (h3.trans_le (min_le_right _ _)))
      have h4 := (lower he h2 (fun t ht => (hst t ht).1) hd0).2
      rw [h0, h1] at h4
      exact h4.trans_lt (h3.trans_le (min_le_left _ _))
  · intro x hx y hy d hd0 c hc0 hxy
    have hy' : psi e y = psi e x + c • d := by rw [← hxy]; abel
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖ung e (psi e x + t • (c • d))‖ < 3 := fun t ht => by
      apply hball
      rw [← hxy]
      exact (convex_ball (psi e p) r).add_smul_sub_mem hx.2.2 hy.2.2 ht
    have h1 := upper he hd0 hc0 hseg
    rw [← hy', hback x hx.2.1, hback y hy.2.1] at h1
    exact h1
  · intro x hx y hy hxy
    rw [← hback x hx.2.1, ← hback y hy.2.1, hxy]

private theorem ofReal_split {p q : ℝ} {a b c : ℝ≥0∞} (ha : ENNReal.ofReal p ≤ a)
    (hb : ENNReal.ofReal q ≤ b)
    {s : ℝ} (hs : 0 ≤ s) (hc : c ≤ ENNReal.ofReal s) (h : c = a + b) : p + q ≤ s := by
  have h1 : ENNReal.ofReal (p + q) ≤ ENNReal.ofReal s :=
    ENNReal.ofReal_add_le.trans ((add_le_add ha hb).trans (h ▸ hc))
  exact (ENNReal.ofReal_le_ofReal_iff hs).mp h1

/-- Local additivity passes from the first distance to the second. -/
private theorem local_add (p : Surf) : ∃ V ∈ 𝓝 p, ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
    F1.edist x y < ε → F1.edist y z < ε → F1.edist x z < ε →
      F1.edist x z = F1.edist x y + F1.edist y z →
      F2.edist x z = F2.edist x y + F2.edist y z := by
  by_cases hp : p ∈ ann
  · have hp0 : X0 p ≠ 0 := fun h0 => by
      have := hp.2.1
      rw [h0] at this
      norm_num at this
    obtain ⟨e, V, hV, ε, hε, hlo, hup, hinj⟩ := local_near (ann_disc hp) hp0
    refine ⟨V, hV, ε, hε, fun x hx y hy z hz hxy hyz hxz hadd => ?_⟩
    refine le_antisymm (fedist_triangle F2 F2_rev x y z) ?_
    by_cases hd0 : psi e z - psi e x = 0
    · -- the endpoints agree
      have hzx : x = z := hinj x hx z hz (sub_eq_zero.mp hd0).symm
      rw [hzx, fedist_self F1 F1_rev] at hadd
      have h1 := add_eq_zero.mp hadd.symm
      have h2 := d2_le z y
      have h3 := d2_le y z
      rw [h1.1, mul_zero] at h2
      rw [h1.2, mul_zero] at h3
      rw [hzx, le_zero_iff.mp h2, le_zero_iff.mp h3, add_zero]
      exact bot_le
    set d := psi e z - psi e x with hd
    have hxzc : psi e z - psi e x = (1 : ℝ) • d := by rw [one_smul]
    have hz' : psi e z = psi e x + (1 : ℝ) • d := by rw [← hxzc]; abel
    have hm := cal_mono hd0 (psi e x) (zero_le_one' ℝ)
    rw [← hz'] at hm
    have hs0 : 0 ≤ cR d (psi e z) - cR d (psi e x) := sub_nonneg.mpr hm.1
    have hu := (hup x hx z hz d hd0 1 zero_le_one hxzc).1
    -- the middle point lies on the segment
    have hb1 : ∃ c : ℝ, 0 ≤ c ∧ psi e y - psi e x = c • d := by
      by_contra hcon
      have hv0 : psi e y - psi e x ≠ 0 := fun h0 => hcon ⟨0, le_rfl, by rw [h0, zero_smul]⟩
      have h1 := cR_strict hd0 hcon
      have h2 := ofReal_split (hlo x hx y hy hxy _ hv0).1 (hlo y hy z hz hyz d hd0).1 hs0 hu hadd
      linarith
    have hb2 : ∃ c : ℝ, 0 ≤ c ∧ psi e z - psi e y = c • d := by
      by_contra hcon
      have hv0 : psi e z - psi e y ≠ 0 := fun h0 => hcon ⟨0, le_rfl, by rw [h0, zero_smul]⟩
      have h1 := cR_strict hd0 hcon
      have h2 := ofReal_split (hlo x hx y hy hxy d hd0).1 (hlo y hy z hz hyz _ hv0).1 hs0 hu hadd
      linarith
    obtain ⟨c1, hc1, hc1'⟩ := hb1
    obtain ⟨c2, hc2, hc2'⟩ := hb2
    have k1 := (hup x hx y hy d hd0 c1 hc1 hc1').2
    have k2 := (hup y hy z hz d hd0 c2 hc2 hc2').2
    have k3 := (hlo x hx z hz hxz d hd0).2
    have m1 := cal_mono hd0 (psi e x) hc1
    have m2 := cal_mono hd0 (psi e y) hc2
    rw [← hc1', add_sub_cancel] at m1
    rw [← hc2', add_sub_cancel] at m2
    refine (add_le_add k1 k2).trans ?_
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr m1.2) (sub_nonneg.mpr m2.2)]
    refine le_trans (le_of_eq (congrArg _ ?_)) k3
    ring
  · obtain ⟨V, hV, ε, hε, h⟩ := local_far hp
    refine ⟨V, hV, ε, hε, fun x hx y hy z hz hxy hyz hxz hadd => ?_⟩
    rw [h x hx z hxz, h x hx y hxy, h y hy z hyz, hadd]

/-- Every geodesic of the first metric is, up to parametrization, one of the second. -/
private theorem geod : GeodesicsAreGeodesics F1 F2 := by
  rintro γ ⟨c, hc⟩
  rcases eq_or_ne c 0 with rfl | hc0
  · refine ⟨OrderIso.refl ℝ, 0, fun t _ => ?_⟩
    obtain ⟨ε, hε, h⟩ := hc t trivial
    refine ⟨ε, hε, fun t₁ _ t₂ _ h₁ h₂ h₁₂ => ?_⟩
    have h1 := h t₁ trivial t₂ trivial h₁ h₂ h₁₂
    have h2 := d2_le (γ t₁) (γ t₂)
    rw [h1, ENNReal.coe_zero, zero_mul, mul_zero] at h2
    rw [ENNReal.coe_zero, zero_mul]
    exact le_zero_iff.mp h2
  have hcpos : (0 : ℝ) < c := lt_of_le_of_ne c.2 (fun h => hc0 (Subtype.ext h.symm))
  have hcof : ∀ s : ℝ, (c : ℝ≥0∞) * ENNReal.ofReal s = ENNReal.ofReal (c * s) := fun s => by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal]
  let instF2 : PseudoEMetricSpace Surf := finSpace F2 F2_rev
  have hadd : ∀ t : ℝ, ∃ ε > 0, ∀ s₁ s₂ s₃, |s₁ - t| < ε → |s₃ - t| < ε → s₁ ≤ s₂ → s₂ ≤ s₃ →
      F2.edist (γ s₁) (γ s₃) = F2.edist (γ s₁) (γ s₂) + F2.edist (γ s₂) (γ s₃) := by
    intro t
    obtain ⟨V, hV, ε, hε, h⟩ := local_add (γ t)
    obtain ⟨ε', hε', h'⟩ := near_of_dist hV
    obtain ⟨δ, hδ, hg⟩ := hc t trivial
    -- a time window on which all distances are small
    obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal (c * η) < min ε ε' := by
      have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal (c * η)) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Tendsto (fun η : ℝ => ENNReal.ofReal (c * η)) (𝓝 0)
            (𝓝 (ENNReal.ofReal (c * 0))) :=
          (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto 0
        rw [mul_zero, ENNReal.ofReal_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      obtain ⟨η, h3, h4⟩ :=
        ((h1.eventually_lt_const (lt_min hε hε')).and self_mem_nhdsWithin).exists
      exact ⟨η, h4, h3⟩
    have hsmall : ∀ s : ℝ, s ≤ η → ENNReal.ofReal (c * s) < min ε ε' := fun s hs =>
      (ENNReal.ofReal_le_ofReal (by gcongr)).trans_lt hηε
    have hmem : ∀ s, |s - t| < min δ (η / 2) → γ s ∈ V := by
      intro s hs
      have hs1 := hs.trans_le (min_le_left _ _)
      have hs2 := abs_lt.mp (hs.trans_le (min_le_right _ _))
      have ht0 : |t - t| < δ := by simpa using hδ
      apply h'
      rcases le_total t s with hts | hts
      · rw [hg t trivial s trivial ht0 hs1 hts, hcof]
        exact (hsmall _ (by linarith)).trans_le (min_le_right _ _)
      · rw [fedist_comm F1 F1_rev, hg s trivial t trivial hs1 ht0 hts, hcof]
        exact (hsmall _ (by linarith)).trans_le (min_le_right _ _)
    refine ⟨min δ (η / 2), lt_min hδ (by positivity), fun s₁ s₂ s₃ h₁ h₃ h₁₂ h₂₃ => ?_⟩
    have a1 := abs_lt.mp h₁
    have a3 := abs_lt.mp h₃
    have h₂ : |s₂ - t| < min δ (η / 2) := abs_lt.mpr ⟨by linarith, by linarith⟩
    have b1 := h₁.trans_le (min_le_left _ _)
    have b2 := h₂.trans_le (min_le_left _ _)
    have b3 := h₃.trans_le (min_le_left _ _)
    have q1 := abs_lt.mp (h₁.trans_le (min_le_right _ _))
    have q3 := abs_lt.mp (h₃.trans_le (min_le_right _ _))
    have e12 := hg s₁ trivial s₂ trivial b1 b2 h₁₂
    have e23 := hg s₂ trivial s₃ trivial b2 b3 h₂₃
    have e13 := hg s₁ trivial s₃ trivial b1 b3 (h₁₂.trans h₂₃)
    rw [hcof] at e12 e23 e13
    refine h _ (hmem s₁ h₁) _ (hmem s₂ h₂) _ (hmem s₃ h₃) ?_ ?_ ?_ ?_
    · rw [e12]; exact (hsmall _ (by linarith)).trans_le (min_le_left _ _)
    · rw [e23]; exact (hsmall _ (by linarith)).trans_le (min_le_left _ _)
    · rw [e13]; exact (hsmall _ (by linarith)).trans_le (min_le_left _ _)
    · have n1 : 0 ≤ (c : ℝ) * (s₂ - s₁) := mul_nonneg hcpos.le (sub_nonneg.mpr h₁₂)
      have n2 : 0 ≤ (c : ℝ) * (s₃ - s₂) := mul_nonneg hcpos.le (sub_nonneg.mpr h₂₃)
      rw [e12, e23, e13, ← ENNReal.ofReal_add n1 n2]
      exact congrArg _ (by ring)
  have hcmp : ∀ t : ℝ, ∃ ε > 0, ∀ s₁ s₂, |s₁ - t| < ε → |s₂ - t| < ε → s₁ ≤ s₂ →
      ENNReal.ofReal (c * (s₂ - s₁)) ≤ F2.edist (γ s₁) (γ s₂) ∧
        F2.edist (γ s₁) (γ s₂) ≤ ENNReal.ofReal (33 * c * (s₂ - s₁)) := by
    intro t
    obtain ⟨ε, hε, h⟩ := hc t trivial
    refine ⟨ε, hε, fun s₁ s₂ h₁ h₂ h₁₂ => ?_⟩
    have h1 := h s₁ trivial s₂ trivial h₁ h₂ h₁₂
    rw [hcof] at h1
    constructor
    · rw [← h1]; exact d1_le _ _
    · have h2 := d2_le (γ s₁) (γ s₂)
      rw [h1, ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc] at h2
      exact h2
  obtain ⟨φ, hφ⟩ := exists_unit_speed γ hcpos hadd hcmp
  refine ⟨φ, 1, fun t _ => ?_⟩
  obtain ⟨ε, hε, h⟩ := hφ t
  refine ⟨ε, hε, fun t₁ _ t₂ _ h₁ h₂ h₁₂ => ?_⟩
  rw [ENNReal.coe_one, one_mul]
  exact h t₁ t₂ h₁ h₂ h₁₂

/--
Resolved false: on every closed surface there are smooth Finsler metrics with the same
unparameterized oriented geodesics that are not related by scaling and addition of a closed 1-form
(J. Lang, Example 1); in particular on a closed surface of genus two, which carries a hyperbolic
metric. Lang's Theorem 1 shows that real-analytic projectively equivalent metrics on a surface of
negative Euler characteristic are so related, and Example 1 that real-analyticity is necessary:
Crofton-type reversible metrics on `S²`, projectively equivalent to the round metric and equal to
it over an open set `V`, glued to handles attached in `V`. Source: AIM workshop Geodesics (2010)
problem list (K. Burns and V. S. Matveev), Question 10.1.3,
https://aimath.org/pastworkshops/geodesicsproblems.pdf; resolution: J. Lang, Projectively
equivalent Finsler metrics on surfaces of negative Euler characteristic, J. Topol. Anal. 14 (2022),
no. 1, 287-296 (arXiv:1908.02701), §1, Theorem 1 and Example 1 ("On any closed surface there are
(non real-analytic) projectively equivalent metrics that are not related by scaling and addition
of a closed 1-form"), https://doi.org/10.1142/S1793525320500491.
-/
public theorem projectiveRigidity_refuted : ¬ projectiveRigidity := by
  intro h
  obtain ⟨c, hc, β, hβ, hF⟩ := h Surf surf_hyperbolic F1 F2 geod
  have hodd : ∀ (y : Surf) (w : TangentSpace (𝓡 2) y), β ⟨y, -w⟩ = -β ⟨y, w⟩ := by
    intro y w
    obtain ⟨U, -, hy, f, -, hf⟩ := hβ y
    rw [hf y hy, hf y hy]
    exact map_neg (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f y) w
  have key : ∀ (y : Surf) (w : TangentSpace (𝓡 2) y), f1 ⟨y, w⟩ = c * (f1 ⟨y, w⟩ + cr ⟨y, w⟩) := by
    intro y w
    have h1 : f1 ⟨y, w⟩ = c * (f1 ⟨y, w⟩ + cr ⟨y, w⟩) + β ⟨y, w⟩ := hF ⟨y, w⟩
    have h2 : f1 ⟨y, -w⟩ = c * (f1 ⟨y, -w⟩ + cr ⟨y, -w⟩) + β ⟨y, -w⟩ := hF ⟨y, -w⟩
    have h3 : f1 ⟨y, -w⟩ = f1 ⟨y, w⟩ := F1_rev ⟨y, w⟩
    have h4 : f1 ⟨y, -w⟩ + cr ⟨y, -w⟩ = f1 ⟨y, w⟩ + cr ⟨y, w⟩ := F2_rev ⟨y, w⟩
    rw [h4, h3, hodd] at h2
    linarith
  let u : E2 := EuclideanSpace.single 0 1
  have hu0 : u 0 = 1 := by simp [u]
  have hu1 : u 1 = 0 := by simp [u]
  have hune : u ≠ 0 := fun h0 => by rw [h0] at hu0; simp at hu0
  have hun : ‖u‖ = 1 := by simp [u]
  -- at the centre of the disc both metrics agree
  have hq : q0 ∉ ann := by
    rintro ⟨-, h1, -⟩
    have : X0 q0 = 0 := by rw [X0, sub_self, smul_zero]
    rw [this] at h1
    norm_num at h1
  have hc1 : c = 1 := by
    have h1 := key q0 u
    have h0 : cr ⟨q0, u⟩ = 0 := cr_out hq u
    rw [h0, add_zero] at h1
    have h2 : 0 < f1 ⟨q0, u⟩ := f1_pos ⟨q0, u⟩ hune
    have h3 : (c - 1) * f1 ⟨q0, u⟩ = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · linarith
    · exact absurd h4 h2.ne'
  -- on the unit circle they differ
  have hy : Y0 u ∈ src := Y0_src (by rw [hun]; norm_num)
  have h1 := key (Y0 u) (frame q0 (k0⁻¹ • u) (Y0 u))
  have h2 : Xi (Y0 u) (frame q0 (k0⁻¹ • u) (Y0 u)) = u := by
    rw [Xi_eq hy, crd_frame hy, smul_smul, mul_inv_cancel₀ k0_pos.ne', one_smul]
  have h3 : cr ⟨Y0 u, frame q0 (k0⁻¹ • u) (Y0 u)⟩ = crofS 1 0 1 0 := by
    change crofS (X0 (Y0 u) 0) (X0 (Y0 u) 1) (Xi (Y0 u) (frame q0 (k0⁻¹ • u) (Y0 u)) 0)
      (Xi (Y0 u) (frame q0 (k0⁻¹ • u) (Y0 u)) 1) = _
    rw [h2, X0_Y0 (by rw [hun]; norm_num), hu0, hu1]
  rw [hc1, h3] at h1
  linarith [crofS_pos]

end

end MathlibExt.Geometry.FinslerProjectiveRigidityHyperbolicSurfaceAIMGeometryProblem268Wanted
