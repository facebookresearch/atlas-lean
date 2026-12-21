/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring


/-!
# Spherical Riemannian derivatives

The radially constant extension realizes the induced spherical gradient and Hessian.
For a function that is twice continuously differentiable on an open neighbourhood of a sphere
of positive radius in dimension at least two,
[`MathlibExt.StatisticalMechanics.SphericalRiemannianDerivativesWanted.spherical_riemannian_derivatives`](https://github.com/facebookresearch/atlas-lean)
identifies the tangential projection, gradient, Hessian correction, and stationarity conditions.
Positive-scaling homogeneity of real degree at least one gives Euler's identity and the Hessian
shifts at general radius, squared radius equal to the dimension, and specified energy density.
The proof differentiates radial normalization, projects its gradient derivative onto the tangent
space, and differentiates the homogeneity identity along a positive ray.

## Main results

- [`MathlibExt.StatisticalMechanics.SphericalRiemannianDerivativesWanted.spherical_riemannian_derivatives`](https://github.com/facebookresearch/atlas-lean)

The private supporting calculations are
`MathlibExt.StatisticalMechanics.SphericalRiemannianDerivativesWanted.normalization_derivative`,
`MathlibExt.StatisticalMechanics.SphericalRiemannianDerivativesWanted.normalized_gradient`,
`MathlibExt.StatisticalMechanics.SphericalRiemannianDerivativesWanted.smooth_gradient`,
`MathlibExt.StatisticalMechanics.SphericalRiemannianDerivativesWanted.homogeneous_euler`, and
`MathlibExt.StatisticalMechanics.SphericalRiemannianDerivativesWanted.projected_normalized_hessian`.

Source: A. Auffinger, G. Ben Arous, and J. Černý, *Random Matrices and Complexity of Spin Glasses*,
CPAM 66 (2013), 165–201. In arXiv:1003.1129v2, (3.8)–(3.9) give the conditional Hessian shift
for the pure spherical spin model. https://doi.org/10.1002/cpa.21422

Source: G. Ben Arous, S. Mei, A. Montanari, and M. Nica, *The Landscape of the Spiked Tensor
Model*, CPAM 72 (2019), 2282–2330. In arXiv:1711.05424v2, §4.3, (66)–(67) give the projected
gradient and Hessian of the spiked tensor objective on the unit sphere.
https://doi.org/10.1002/cpa.21861

These passages do not prove the full statement here for arbitrary radius and real homogeneity
degree.
-/

@[expose] public section

open scoped Topology

namespace MathlibExt.StatisticalMechanics.SphericalRiemannianDerivativesWanted

private theorem normalization_derivative (N : ℕ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => (r / ‖y‖) • y)
      ((r / ‖x‖) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
        (r / ‖x‖ ^ 3) • (innerSL ℝ x).smulRight x) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    convert h using 1
    ext1 v
    simp [two_smul]
    field_simp; ring
  have hc := ((hasDerivAt_inv hn).comp_hasFDerivAt x hnorm).const_mul r
  convert hc.smul (hasFDerivAt_id x) using 1
  · funext y
    simp [div_eq_mul_inv]
  · ext1 v
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, Function.comp_def,
      smul_eq_mul, smul_smul, id_eq, div_eq_mul_inv]
    have he : r / ‖x‖ ^ 3 = r * (-(‖x‖ ^ 2)⁻¹ * ‖x‖⁻¹) * (-1) := by
      field_simp
    rw [← div_eq_mul_inv r ‖x‖, ← div_eq_mul_inv r (‖x‖ ^ 3)]
    rw [he]
    module
private theorem normalized_gradient (N : ℕ) (r : ℝ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (hx : x ≠ 0) (hF : DifferentiableAt ℝ F ((r / ‖x‖) • x)) :
    gradient (fun y : EuclideanSpace ℝ (Fin N) => F ((r / ‖y‖) • y)) x =
      (r / ‖x‖) • gradient F ((r / ‖x‖) • x) -
        (r / ‖x‖ ^ 3 * inner ℝ x (gradient F ((r / ‖x‖) • x))) • x := by
  have hc := hF.hasFDerivAt.comp (f := fun y => (r / ‖y‖) • y) x
    (normalization_derivative N r x hx)
  apply hc.hasGradientAt.gradient.trans
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
  ext1 v
  simp only [LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
    sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
    inner_sub_left, real_inner_smul_left]
  rw [← inner_gradient_left]
  simp only [inner_sub_right, inner_gradient_left]
  rw [real_inner_comm (gradient F ((r / ‖x‖) • x)) x]
  simp only [map_smul, smul_eq_mul]
  rw [← inner_gradient_left]
  simp only [← inner_gradient_left]
  change r / ‖x‖ * inner ℝ (gradient F ((r / ‖x‖) • x)) v -
    r / ‖x‖ ^ 3 * (inner ℝ x v * inner ℝ (gradient F ((r / ‖x‖) • x)) x) = _
  ring
private theorem smooth_gradient (N : ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (hF : ContDiffAt ℝ 2 F x) :
    ContDiffAt ℝ 1 (gradient F) x := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ F) x := hF.fderiv_right (by norm_num)
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearEquiv
    |>.contDiff).contDiffAt.comp x hD
private theorem homogeneous_euler (N : ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (hF : DifferentiableAt ℝ F x)
    (p : ℝ) (hp : 1 ≤ p)
    (hhom : ∀ t : ℝ, 0 < t → ∀ y : EuclideanSpace ℝ (Fin N), F (t • y) = t ^ p * F y) :
    inner ℝ x (gradient F x) = p * F x := by
  have hs : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hc : HasDerivAt (fun t : ℝ => F (t • x)) (inner ℝ x (gradient F x)) 1 := by
    have hF' : DifferentiableAt ℝ F ((1 : ℝ) • x) := by simpa only [one_smul] using hF
    have h := hF'.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • x) 1 hs
    simpa only [one_smul, Function.comp_def, inner_gradient_right, RCLike.conj_to_real] using h
  have heq : (fun t : ℝ => F (t • x)) =ᶠ[𝓝 1] fun t => t ^ p * F x := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
    exact hhom t ht x
  have hd := (Real.hasDerivAt_rpow_const (x := 1) (p := p) (Or.inr hp)).mul_const (F x)
  simpa only [Real.one_rpow, mul_one] using (hc.congr_of_eventuallyEq heq.symm).unique hd
private theorem projected_normalized_hessian (N : ℕ) (r : ℝ) (hr : 0 < r)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (hx : ‖x‖ = r) (hF : ContDiffAt ℝ 2 F x) :
    let T : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := (ℝ ∙ x)ᗮ
    let Q := T.orthogonalProjectionOnto
    let R := fun y : EuclideanSpace ℝ (Fin N) => (r / ‖y‖) • y
    Q.comp ((fderiv ℝ (gradient (F ∘ R)) x).comp T.subtypeL) =
      Q.comp ((fderiv ℝ (gradient F) x).comp T.subtypeL) -
        (inner ℝ x (gradient F x) / r ^ 2) • ContinuousLinearMap.id ℝ T := by
  dsimp only
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := (ℝ ∙ x)ᗮ
  let Q := T.orthogonalProjectionOnto
  let R := fun y : EuclideanSpace ℝ (Fin N) => (r / ‖y‖) • y
  let c := fun y : EuclideanSpace ℝ (Fin N) => r / ‖y‖
  let k := fun y => gradient F (R y)
  let b := fun y => r / ‖y‖ ^ 3 * inner ℝ y (k y)
  have hn : ‖x‖ ≠ 0 := hx ▸ hr.ne'
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hn
  have hRx : R x = x := by simp [R, hx, div_self hr.ne']
  have hc : ContDiffAt ℝ 2 c x :=
    contDiffAt_const.div (contDiffAt_norm ℝ hx0) hn
  have hR : ContDiffAt ℝ 2 R x := hc.smul contDiffAt_id
  have hFR : ContDiffAt ℝ 2 F (R x) := by simpa only [hRx] using hF
  have hk : ContDiffAt ℝ 1 k x :=
    (smooth_gradient N F (R x) hFR).comp x (hR.of_le (by norm_num))
  have hb : DifferentiableAt ℝ b x := by
    exact ((contDiffAt_const.div ((contDiffAt_norm ℝ hx0).pow 3) (pow_ne_zero 3 hn)).mul
      (contDiffAt_id.inner ℝ hk)).differentiableAt one_ne_zero
  have hd := ((hc.differentiableAt (by norm_num)).hasFDerivAt.smul
    (hk.differentiableAt one_ne_zero).hasFDerivAt).sub
    (hb.hasFDerivAt.smul (hasFDerivAt_id x))
  have heq : gradient (F ∘ R) =ᶠ[𝓝 x] fun y => c y • k y - b y • y := by
    filter_upwards [eventually_ne_nhds hx0,
      hR.continuousAt.eventually (hFR.eventually (by norm_num))] with y hy hFy
    exact normalized_gradient N r F y hy (hFy.differentiableAt (by norm_num))
  have hgrad := hd.congr_of_eventuallyEq heq
  have hcder : fderiv ℝ c x = -(r / ‖x‖ ^ 3) • innerSL ℝ x := by
    have hnorm := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _)] at hnorm
    have h := ((hasDerivAt_inv hn).comp_hasFDerivAt x hnorm).const_mul r
    have he : c = (fun y => r * ((fun z : ℝ => z⁻¹) ∘ norm) y) := by
      funext y
      exact div_eq_mul_inv r ‖y‖
    rw [he, h.fderiv]
    ext1 v
    simp [two_smul, smul_smul, div_eq_mul_inv]
    ; field_simp
    ; ring
  have hkder : fderiv ℝ k x = (fderiv ℝ (gradient F) x).comp
      ((r / ‖x‖) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
        (r / ‖x‖ ^ 3) • (innerSL ℝ x).smulRight x) := by
    have h := (smooth_gradient N F (R x) hFR).differentiableAt one_ne_zero
    simpa only [k, Function.comp_def, hRx] using (h.hasFDerivAt.comp (f := R) x
      (normalization_derivative N r x hx0)).fderiv
  change Q.comp ((fderiv ℝ (gradient (F ∘ R)) x).comp T.subtypeL) = _
  rw [hgrad.fderiv]
  ext1 v
  have hv : inner ℝ x (v : EuclideanSpace ℝ (Fin N)) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  have hQx : Q x = 0 := Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero x
  have hQv : Q (v : EuclideanSpace ℝ (Fin N)) = v := by
    exact T.orthogonalProjectionOnto_mem_subspace_eq_self v
  suffices Q ((fderiv ℝ (gradient F) x) v) - (r / r ^ 3 * fderiv ℝ F x x) • v =
      Q ((fderiv ℝ (gradient F) x) v) - (fderiv ℝ F x x / r ^ 2) • v by
    simpa [ContinuousLinearMap.comp_apply, hcder, hkder, c, k, b, hRx, hx, hv,
      hQx, hQv, div_self hr.ne', map_smul, Q, T] using this
  have he : r / r ^ 3 * fderiv ℝ F x x = fderiv ℝ F x x / r ^ 2 := by
    field_simp
  rw [he]

/-- **Projecting the gradient and correcting the Hessian on a sphere.**
Let $N \ge 2$, $r > 0$, and let
$F : \mathbb{R}^N \to \mathbb{R}$ be $C^2$ on an open neighbourhood $U$ of
$S^{N-1}(r)$. At $\|\sigma\|=r$, put
$T=(\mathbb{R}\sigma)^\perp=\{\tau:\langle\tau,\sigma\rangle=0\}$,
let $i:T\hookrightarrow\mathbb{R}^N$ be inclusion, let $Q:\mathbb{R}^N\to T$
be orthogonal projection, and put $P=iQ$.

For the induced round metric, realize the spherical derivatives using the radially constant
extension $G(x)=F((r/\|x\|)x)$ for $x\ne0$, with $G(0)=F(0)$:
$g=Q\nabla G(\sigma)$ and $H_{\mathbb S}=Q D(\nabla G)(\sigma)i$.
Write $H=D(\nabla F)(\sigma)$ for the ambient Hessian and $A=QHPi$ for its
restriction after tangential projection. Then
$P=I-r^{-2}\sigma\sigma^\top$,
$ig=P\nabla F(\sigma)=\nabla F(\sigma)-\mu\sigma$, and
$H_{\mathbb S}=A-\mu I_T$, where
$\mu=r^{-2}\langle\sigma,\nabla F(\sigma)\rangle$.
Moreover, $g=0$ iff $\nabla F(\sigma)=\lambda\sigma$ for some real $\lambda$,
and iff $\nabla F(\sigma)=\mu\sigma$.

For real $p\ge1$, homogeneity means $F(tx)=t^pF(x)$ for every $t>0$ and $x$.
Then $\langle\sigma,\nabla F(\sigma)\rangle=pF(\sigma)$ and
$H_{\mathbb S}=A-(pF(\sigma)/r^2)I_T$.
If $r^2=N$ (equivalently $r=\sqrt N$), this is
$H_{\mathbb S}=A-(pF(\sigma)/N)I_T$; if also $F(\sigma)=Nu$, it is
$H_{\mathbb S}=A-puI_T$. This includes homogeneous polynomials of integer degree.

Source: A. Auffinger, G. Ben Arous, and J. Černý, *Random Matrices and Complexity of Spin Glasses*,
CPAM 66 (2013), 165–201. In arXiv:1003.1129v2, (3.8)–(3.9) give the conditional Hessian shift
for the pure spherical spin model. https://doi.org/10.1002/cpa.21422

Source: G. Ben Arous, S. Mei, A. Montanari, and M. Nica, *The Landscape of the Spiked Tensor
Model*, CPAM 72 (2019), 2282–2330. In arXiv:1711.05424v2, §4.3, (66)–(67) give the projected
gradient and Hessian of the spiked tensor objective on the unit sphere.
https://doi.org/10.1002/cpa.21861

These passages do not prove the full statement here for arbitrary radius and real homogeneity
degree. -/
public theorem spherical_riemannian_derivatives
    (N : ℕ) (_hN : 2 ≤ N) (r : ℝ) (_hr : 0 < r)
    (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin N))) (_hU : IsOpen U)
    (_hSphere : {x : EuclideanSpace ℝ (Fin N) | ‖x‖ = r} ⊆ U)
    (_hF : ContDiffOn ℝ 2 F U)
    (σ : EuclideanSpace ℝ (Fin N)) (_hσ : ‖σ‖ = r) :
    let T : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := (ℝ ∙ σ)ᗮ
    let P := T.starProjection
    let Q := T.orthogonalProjectionOnto
    let G := fun x : EuclideanSpace ℝ (Fin N) => F ((r / ‖x‖) • x)
    let g := Q (gradient G σ)
    let H := fderiv ℝ (gradient F) σ
    let A := (Q.comp (H.comp P)).comp T.subtypeL
    let H𝕊 := Q.comp ((fderiv ℝ (gradient G) σ).comp T.subtypeL)
    let μ := inner ℝ σ (gradient F σ) / r ^ 2
    (∀ τ : EuclideanSpace ℝ (Fin N), τ ∈ T ↔ inner ℝ τ σ = 0) ∧
    P = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
      (r ^ 2)⁻¹ • (innerSL ℝ σ).smulRight σ ∧
    ((g : EuclideanSpace ℝ (Fin N)) = P (gradient F σ) ∧
      P (gradient F σ) = gradient F σ - μ • σ) ∧
    H𝕊 = A - μ • ContinuousLinearMap.id ℝ T ∧
    (g = 0 ↔ ∃ c : ℝ, gradient F σ = c • σ) ∧
    (g = 0 ↔ gradient F σ = μ • σ) ∧
    (∀ (p : ℝ) (_hp : 1 ≤ p)
        (_hhom : ∀ (t : ℝ), 0 < t → ∀ x : EuclideanSpace ℝ (Fin N),
          F (t • x) = t ^ p * F x),
      inner ℝ σ (gradient F σ) = p * F σ ∧
      H𝕊 = A - (p * F σ / r ^ 2) • ContinuousLinearMap.id ℝ T ∧
      (r ^ 2 = (N : ℝ) →
        H𝕊 = A - (p / (N : ℝ) * F σ) • ContinuousLinearMap.id ℝ T ∧
        ∀ (u : ℝ), F σ = (N : ℝ) * u →
          H𝕊 = A - (p * u) • ContinuousLinearMap.id ℝ T))
    := by
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := (ℝ ∙ σ)ᗮ
  let P := T.starProjection
  let Q := T.orthogonalProjectionOnto
  let G := fun x : EuclideanSpace ℝ (Fin N) => F ((r / ‖x‖) • x)
  let g := Q (gradient G σ)
  let H := fderiv ℝ (gradient F) σ
  let A := (Q.comp (H.comp P)).comp T.subtypeL
  let H𝕊 := Q.comp ((fderiv ℝ (gradient G) σ).comp T.subtypeL)
  let μ := inner ℝ σ (gradient F σ) / r ^ 2
  change (∀ τ : EuclideanSpace ℝ (Fin N), τ ∈ T ↔ inner ℝ τ σ = 0) ∧
    P = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
      (r ^ 2)⁻¹ • (innerSL ℝ σ).smulRight σ ∧
    ((g : EuclideanSpace ℝ (Fin N)) = P (gradient F σ) ∧
      P (gradient F σ) = gradient F σ - μ • σ) ∧
    H𝕊 = A - μ • ContinuousLinearMap.id ℝ T ∧
    (g = 0 ↔ ∃ c : ℝ, gradient F σ = c • σ) ∧
    (g = 0 ↔ gradient F σ = μ • σ) ∧ _
  have hF : ContDiffAt ℝ 2 F σ := _hF.contDiffAt (_hU.mem_nhds (_hSphere _hσ))
  have hn : ‖σ‖ ≠ 0 := _hσ ▸ _hr.ne'
  have hσ0 : σ ≠ 0 := norm_ne_zero_iff.mp hn
  have hP : P = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
      (r ^ 2)⁻¹ • (innerSL ℝ σ).smulRight σ := by
    ext1 v
    simp [P, T, Submodule.starProjection_orthogonal, Submodule.starProjection_singleton,
      _hσ, div_eq_mul_inv, mul_smul, mul_comm]
  have hPa : P (gradient F σ) = gradient F σ - μ • σ := by
    rw [hP]
    simp [μ, div_eq_mul_inv, mul_smul, mul_comm]
  have hc : r / r ^ 3 * inner ℝ σ (gradient F σ) = μ := by
    dsimp [μ]
    field_simp
  have hFG : DifferentiableAt ℝ F ((r / ‖σ‖) • σ) := by
    simpa only [_hσ, div_self _hr.ne', one_smul] using hF.differentiableAt (by norm_num)
  have hG : gradient G σ = P (gradient F σ) := by
    rw [hPa]
    simpa only [G, _hσ, div_self _hr.ne', one_smul, hc] using
      normalized_gradient N r F σ hσ0 hFG
  have hg : (g : EuclideanSpace ℝ (Fin N)) = P (gradient F σ) := by
    change P (gradient G σ) = P (gradient F σ)
    rw [hG]
    exact T.starProjection_mem_subspace_eq_self (T.orthogonalProjectionOnto (gradient F σ))
  have hA : A = Q.comp (H.comp T.subtypeL) := by
    ext1 v
    simp only [A, ContinuousLinearMap.comp_apply]
    change Q (H (T.starProjection (v : EuclideanSpace ℝ (Fin N)))) = Q (H v)
    rw [T.starProjection_mem_subspace_eq_self v]
  have hH : H𝕊 = A - μ • ContinuousLinearMap.id ℝ T := by
    rw [hA]
    exact projected_normalized_hessian N r _hr F σ _hσ hF
  have hs : g = 0 ↔ gradient F σ = μ • σ := by
    constructor
    · intro hz
      have hz' : (g : EuclideanSpace ℝ (Fin N)) = 0 := congrArg Subtype.val hz
      rw [hg, hPa, sub_eq_zero] at hz'
      exact hz'
    · intro hz
      apply Subtype.ext
      change (g : EuclideanSpace ℝ (Fin N)) = 0
      rw [hg, hPa, hz, sub_self]
  refine ⟨fun τ => Submodule.mem_orthogonal_singleton_iff_inner_left,
    hP, ⟨hg, hPa⟩, hH, ?_, hs, ?_⟩
  · constructor
    · intro hz
      exact ⟨μ, hs.mp hz⟩
    · rintro ⟨c, hc⟩
      apply Subtype.ext
      change P (gradient G σ) = 0
      rw [hG, hc, map_smul, Submodule.starProjection_orthogonalComplement_singleton_eq_zero,
        smul_zero, map_zero]
  · intro p hp hhom
    have he := homogeneous_euler N F σ (hF.differentiableAt (by norm_num)) p hp hhom
    have hμ : μ = p * F σ / r ^ 2 := by dsimp only [μ]; rw [he]
    refine ⟨he, hμ ▸ hH, ?_⟩
    intro hrN
    have hN0 : (N : ℝ) ≠ 0 := hrN ▸ pow_ne_zero 2 _hr.ne'
    have hcN : p * F σ / r ^ 2 = p / (N : ℝ) * F σ := by
      rw [hrN]
      ring
    refine ⟨by rw [← hcN, ← hμ]; exact hH, ?_⟩
    intro u hu
    have hcu : p * F σ / r ^ 2 = p * u := by
      rw [hrN, hu]
      field_simp
    rw [← hcu, ← hμ]
    exact hH

end MathlibExt.StatisticalMechanics.SphericalRiemannianDerivativesWanted
