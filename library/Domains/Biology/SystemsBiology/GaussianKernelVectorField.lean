/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import MathlibExt.Analysis.ODE.LinearizedInstability
import Mathlib.Tactic

/-!
# Jacobian, acceleration and curvature of a Gaussian-kernel vector field

* `Domains.Biology.SystemsBiology.GaussianKernelVectorField.gaussianKernelField`: for a bandwidth
  $w > 0$, control points $\tilde x_j$ and coefficient vectors $c_j$ in $\mathbb R^k$, the vector
  field $f(x) = \sum_j \exp(-w \lVert x - \tilde x_j \rVert^2) c_j$ on $\mathbb R^k$.
* `Domains.Biology.SystemsBiology.GaussianKernelVectorField.jacobian`: at every point, $f$ is
  differentiable with Jacobian $J = -2 w C^{\top} K D$.
* `Domains.Biology.SystemsBiology.GaussianKernelVectorField.divergence`: at every point, the
  divergence of $f$, the trace of $J$, is $-2 w \sum_j \Gamma_j \langle x - \tilde x_j, c_j \rangle$
  with $\Gamma_j = \exp(-w \lVert x - \tilde x_j \rVert^2)$.
* `Domains.Biology.SystemsBiology.GaussianKernelVectorField.acceleration`: along a streamline, the
  velocity $v$ has acceleration $J v$.
* `Domains.Biology.SystemsBiology.GaussianKernelVectorField.curvature`: along a streamline where
  the velocity $v$ does not vanish, the curvature vector is
  $(J v \, (v \cdot v) - v \, (v \cdot J v)) / \lVert v \rVert^4$.
* `Domains.Biology.SystemsBiology.GaussianKernelVectorField.curl`: in dimension $3$, the curl of
  $f$, read off the antisymmetric part of $J$, is
  $-2 w \sum_j \Gamma_j \, (x - \tilde x_j) \times c_j$.
* `Domains.Biology.SystemsBiology.GaussianKernelVectorField.gene_space`: for every linear map $Q$,
  the field $x \mapsto Q f(Q^{\top} x)$ has Jacobian $Q J Q^{\top}$.
* `Domains.Biology.SystemsBiology.GaussianKernelVectorField.trace_neg_of_forall_re_neg`: a real
  square matrix of size at least $1$ whose eigenvalues all have negative real part, such as the
  Jacobian at a hyperbolic attracting fixed point, has negative trace.
* `Domains.Biology.SystemsBiology.GaussianKernelVectorField.trace_nonpos_of_stable`: at a stable
  fixed point of a continuously differentiable vector field, the Jacobian has nonpositive trace.
* `Domains.Biology.SystemsBiology.GaussianKernelVectorField.exists_trace_neg_not_attracting`: some
  linear vector field on $\mathbb R^2$ has negative divergence at a fixed point that is not
  attracting.
-/

public section

namespace Domains.Biology.SystemsBiology.GaussianKernelVectorField

open Filter Topology

variable {k m : ℕ}

/-- **Gaussian-kernel vector field.** Let $w > 0$ be a bandwidth parameter, let
$\tilde x_1, \dots, \tilde x_m \in \mathbb R^k$ be control points and
$c_1, \dots, c_m \in \mathbb R^k$ coefficient vectors, and let
$\Gamma(x, \tilde x) = \exp(-w \lVert x - \tilde x \rVert^2)$ be the Gaussian kernel, with
$\lVert \cdot \rVert$ the Euclidean norm. The vector field $f : \mathbb R^k \to \mathbb R^k$ is

$$f(x) = \sum_{j=1}^{m} \Gamma(x, \tilde x_j) \, c_j,$$

the form produced by kernel regression of velocities in a reproducing kernel Hilbert space. With no
control points ($m = 0$) it is the zero field.

Source: as defined on the repository page [Jacobian, acceleration and curvature of a
Gaussian-kernel vector field](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/differential-geometry-of-single-cell-vector-fields/jacobian-acceleration-and-curvature-of-a-gaussian-kernel-vector-field.md),
which credits [X. Qiu, Y. Zhang, J. D. Martin-Rufino, C. Weng, S. Hosseinzadeh, D. Yang,
A. N. Pogson, M. Y. Hein, K. H. J. Min, L. Wang, et al., *Mapping transcriptomic vector fields of
single cells* (STAR Methods, *Differential geometry analysis of the reconstructed single-cell
vector field* and *Vector Field Reconstruction in the Reproducing Kernel Hilbert
Space*)][qiu2022mapping] (not read; unverified). -/
@[nolint unusedArguments]
noncomputable def gaussianKernelField (w : ℝ) (_hw : 0 < w)
    (xt c : Fin m → EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  ∑ j, Real.exp (-(w * ‖x - xt j‖ ^ 2)) • c j

theorem gaussianKernelField_apply (w : ℝ) (hw : 0 < w) (xt c : Fin m → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) :
    gaussianKernelField w hw xt c x = ∑ j, Real.exp (-(w * ‖x - xt j‖ ^ 2)) • c j := by
  unfold gaussianKernelField
  rfl

private theorem hasFDerivAt_kernel (w : ℝ) (x x' : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin k) => Real.exp (-(w * ‖y - x'‖ ^ 2)))
      ((-2 * w * Real.exp (-(w * ‖x - x'‖ ^ 2))) • innerSL ℝ (x - x')) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin k) => y - x')
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) x := (hasFDerivAt_id x).sub_const x'
  have h2 := ((h1.norm_sq.const_mul w).neg).exp
  convert h2 using 1
  ext h
  simp [innerSL_apply_apply, Pi.neg_apply]
  ring

private theorem hasFDerivAt_field (w : ℝ) (hw : 0 < w) (xt c : Fin m → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (gaussianKernelField w hw xt c)
      (∑ j, ((-2 * w * Real.exp (-(w * ‖x - xt j‖ ^ 2))) • innerSL ℝ (x - xt j)).smulRight (c j))
      x := by
  have hfun : gaussianKernelField w hw xt c =
      fun y => ∑ j, Real.exp (-(w * ‖y - xt j‖ ^ 2)) • c j :=
    funext fun y => gaussianKernelField_apply w hw xt c y
  rw [hfun]
  exact HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_kernel w x (xt j)).smul_const (c j)

private theorem fderiv_single_apply (w : ℝ) (hw : 0 < w) (xt c : Fin m → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) (a b : Fin k) :
    fderiv ℝ (gaussianKernelField w hw xt c) x (EuclideanSpace.single b 1) a =
      -2 * w * ∑ j, Real.exp (-(w * ‖x - xt j‖ ^ 2)) * (c j a * (x - xt j) b) := by
  rw [(hasFDerivAt_field w hw xt c x).fderiv]
  simp only [neg_mul, map_sub, neg_smul, sum_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    smul_apply, sub_apply, coe_innerSL_apply, smul_eq_mul,
    Finset.sum_neg_distrib, PiLp.neg_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, PiLp.sub_apply, neg_inj, Finset.mul_sum, EuclideanSpace.inner_single_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp
  ring

/-- **Jacobian of a Gaussian-kernel vector field.** Let $w > 0$, let
$\tilde x_1, \dots, \tilde x_m \in \mathbb R^k$ be control points and
$c_1, \dots, c_m \in \mathbb R^k$ coefficient vectors, let
$\Gamma(x, \tilde x) = \exp(-w \lVert x - \tilde x \rVert^2)$, and let
$f(x) = \sum_j \Gamma(x, \tilde x_j) c_j$. At every point $x \in \mathbb R^k$ the kernel has
derivative $\partial_x \Gamma(x, \tilde x) = -2 w \, \Gamma(x, \tilde x) (x - \tilde x)^{\top}$ for
every $\tilde x$, and $f$ is differentiable with Jacobian

$$J(x) = -2 w \sum_{j=1}^{m} \Gamma(x, \tilde x_j) \, c_j (x - \tilde x_j)^{\top}
  = -2 w \, C^{\top} K D,$$

where $C$ is the $m \times k$ matrix with rows $c_j$, $K$ is the diagonal matrix with entries
$\Gamma(x, \tilde x_j)$, and $D$ is the $m \times k$ matrix with rows $x - \tilde x_j$; the entry
$J_{a b}$ is the derivative of the $a$-th component of $f$ in the $b$-th coordinate direction.

Source: as stated on the repository page [Jacobian, acceleration and curvature of a
Gaussian-kernel vector field](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/differential-geometry-of-single-cell-vector-fields/jacobian-acceleration-and-curvature-of-a-gaussian-kernel-vector-field.md),
which credits [X. Qiu, Y. Zhang, J. D. Martin-Rufino, C. Weng, S. Hosseinzadeh, D. Yang,
A. N. Pogson, M. Y. Hein, K. H. J. Min, L. Wang, et al., *Mapping transcriptomic vector fields of
single cells* (STAR Methods, *Differential geometry analysis of the reconstructed single-cell
vector field* and *Vector Field Reconstruction in the Reproducing Kernel Hilbert
Space*)][qiu2022mapping] (not read; unverified). -/
theorem jacobian (w : ℝ) (hw : 0 < w) (xt c : Fin m → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) :
    (∀ x' : EuclideanSpace ℝ (Fin k),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin k) => Real.exp (-(w * ‖y - x'‖ ^ 2)))
        ((-2 * w * Real.exp (-(w * ‖x - x'‖ ^ 2))) • innerSL ℝ (x - x')) x) ∧
    HasFDerivAt (gaussianKernelField w hw xt c)
      (∑ j, ((-2 * w * Real.exp (-(w * ‖x - xt j‖ ^ 2))) • innerSL ℝ (x - xt j)).smulRight (c j))
      x ∧
    ∀ a b : Fin k, fderiv ℝ (gaussianKernelField w hw xt c) x (EuclideanSpace.single b 1) a =
      -2 * w * ((Matrix.of fun j a => c j a).transpose *
        Matrix.diagonal (fun j => Real.exp (-(w * ‖x - xt j‖ ^ 2))) *
          Matrix.of fun j b => (x - xt j) b) a b := by
  refine ⟨fun x' => hasFDerivAt_kernel w x x', hasFDerivAt_field w hw xt c x, fun a b => ?_⟩
  rw [fderiv_single_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Divergence of a Gaussian-kernel vector field.** Let $w > 0$, let
$\tilde x_1, \dots, \tilde x_m \in \mathbb R^k$ be control points and
$c_1, \dots, c_m \in \mathbb R^k$ coefficient vectors, let
$\Gamma(x, \tilde x) = \exp(-w \lVert x - \tilde x \rVert^2)$, and let
$f(x) = \sum_j \Gamma(x, \tilde x_j) c_j$ with Jacobian $J$. At every point $x$ the divergence of
$f$, the sum $\nabla \cdot f = \sum_a \partial f_a / \partial x_a$ of the diagonal entries of $J$,
is

$$\nabla \cdot f(x) = \operatorname{tr} J(x)
  = -2 w \sum_{j=1}^{m} \Gamma(x, \tilde x_j) \, \langle x - \tilde x_j, c_j \rangle.$$

Source: as stated on the repository page [Jacobian, acceleration and curvature of a
Gaussian-kernel vector field](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/differential-geometry-of-single-cell-vector-fields/jacobian-acceleration-and-curvature-of-a-gaussian-kernel-vector-field.md),
which credits [X. Qiu, Y. Zhang, J. D. Martin-Rufino, C. Weng, S. Hosseinzadeh, D. Yang,
A. N. Pogson, M. Y. Hein, K. H. J. Min, L. Wang, et al., *Mapping transcriptomic vector fields of
single cells* (STAR Methods, *Differential geometry analysis of the reconstructed single-cell
vector field* and *Vector Field Reconstruction in the Reproducing Kernel Hilbert
Space*)][qiu2022mapping] (not read; unverified). -/
theorem divergence (w : ℝ) (hw : 0 < w) (xt c : Fin m → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) :
    Matrix.trace (Matrix.of fun a b : Fin k =>
        fderiv ℝ (gaussianKernelField w hw xt c) x (EuclideanSpace.single b 1) a) =
      -2 * w * ∑ j, Real.exp (-(w * ‖x - xt j‖ ^ 2)) * inner ℝ (x - xt j) (c j) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, fderiv_single_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

/-- **Acceleration along a streamline.** Let $w > 0$, let
$\tilde x_1, \dots, \tilde x_m \in \mathbb R^k$ be control points and
$c_1, \dots, c_m \in \mathbb R^k$ coefficient vectors, let
$f(x) = \sum_j \exp(-w \lVert x - \tilde x_j \rVert^2) c_j$ with Jacobian $J$, and let $x(t)$ be a
streamline of $f$, a curve with $\dot x(t) = f(x(t))$ at a time $t$. Then the velocity $v = f(x(t))$
along it has acceleration

$$a = \frac{d}{dt} f(x(t)) = J(x(t)) \, v.$$

Source: as stated on the repository page [Jacobian, acceleration and curvature of a
Gaussian-kernel vector field](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/differential-geometry-of-single-cell-vector-fields/jacobian-acceleration-and-curvature-of-a-gaussian-kernel-vector-field.md),
which credits [X. Qiu, Y. Zhang, J. D. Martin-Rufino, C. Weng, S. Hosseinzadeh, D. Yang,
A. N. Pogson, M. Y. Hein, K. H. J. Min, L. Wang, et al., *Mapping transcriptomic vector fields of
single cells* (STAR Methods, *Differential geometry analysis of the reconstructed single-cell
vector field* and *Vector Field Reconstruction in the Reproducing Kernel Hilbert
Space*)][qiu2022mapping] (not read; unverified). -/
theorem acceleration (w : ℝ) (hw : 0 < w) (xt c : Fin m → EuclideanSpace ℝ (Fin k))
    (γ : ℝ → EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (hγ : HasDerivAt γ (gaussianKernelField w hw xt c (γ t)) t) :
    HasDerivAt (fun s => gaussianKernelField w hw xt c (γ s))
      (fderiv ℝ (gaussianKernelField w hw xt c) (γ t) (gaussianKernelField w hw xt c (γ t))) t :=
  (hasFDerivAt_field w hw xt c (γ t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hγ

/-- **Curvature of a streamline.** Let $w > 0$, let
$\tilde x_1, \dots, \tilde x_m \in \mathbb R^k$ be control points and
$c_1, \dots, c_m \in \mathbb R^k$ coefficient vectors, let
$f(x) = \sum_j \exp(-w \lVert x - \tilde x_j \rVert^2) c_j$ with Jacobian $J$, and let $x(t)$ be a
streamline of $f$, a curve with $\dot x(t) = f(x(t))$ at a time $t$, whose velocity
$v = f(x(t))$ is not zero. Then the unit tangent $v / \lVert v \rVert$ is differentiable at $t$, and
the curvature vector of the streamline is

$$\kappa = \frac{1}{\lVert v \rVert} \frac{d}{dt} \frac{v}{\lVert v \rVert}
  = \frac{J v \, (v \cdot v) - v \, (v \cdot J v)}{\lVert v \rVert^4},$$

with $J = J(x(t))$; the statement gives the derivative of $v / \lVert v \rVert$ as
$\lVert v \rVert \kappa$.

Source: as stated on the repository page [Jacobian, acceleration and curvature of a
Gaussian-kernel vector field](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/differential-geometry-of-single-cell-vector-fields/jacobian-acceleration-and-curvature-of-a-gaussian-kernel-vector-field.md),
which credits [X. Qiu, Y. Zhang, J. D. Martin-Rufino, C. Weng, S. Hosseinzadeh, D. Yang,
A. N. Pogson, M. Y. Hein, K. H. J. Min, L. Wang, et al., *Mapping transcriptomic vector fields of
single cells* (STAR Methods, *Differential geometry analysis of the reconstructed single-cell
vector field* and *Vector Field Reconstruction in the Reproducing Kernel Hilbert
Space*)][qiu2022mapping] (not read; unverified). -/
theorem curvature (w : ℝ) (hw : 0 < w) (xt c : Fin m → EuclideanSpace ℝ (Fin k))
    (γ : ℝ → EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (hγ : HasDerivAt γ (gaussianKernelField w hw xt c (γ t)) t)
    (hv : gaussianKernelField w hw xt c (γ t) ≠ 0) :
    HasDerivAt
      (fun s => ‖gaussianKernelField w hw xt c (γ s)‖⁻¹ • gaussianKernelField w hw xt c (γ s))
      (‖gaussianKernelField w hw xt c (γ t)‖ • ((‖gaussianKernelField w hw xt c (γ t)‖ ^ 4)⁻¹ •
        (inner ℝ (gaussianKernelField w hw xt c (γ t)) (gaussianKernelField w hw xt c (γ t)) •
            fderiv ℝ (gaussianKernelField w hw xt c) (γ t) (gaussianKernelField w hw xt c (γ t)) -
          inner ℝ (gaussianKernelField w hw xt c (γ t))
              (fderiv ℝ (gaussianKernelField w hw xt c) (γ t)
                (gaussianKernelField w hw xt c (γ t))) •
            gaussianKernelField w hw xt c (γ t)))) t := by
  set v := gaussianKernelField w hw xt c (γ t) with hvdef
  set a := fderiv ℝ (gaussianKernelField w hw xt c) (γ t) v with hadef
  have hu : HasDerivAt (fun s => gaussianKernelField w hw xt c (γ s)) a t :=
    acceleration w hw xt c γ t hγ
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hvne : ‖v‖ ≠ 0 := hvpos.ne'
  have hn : HasDerivAt (fun s => ‖gaussianKernelField w hw xt c (γ s)‖) (inner ℝ v a / ‖v‖) t := by
    have h := hu.norm_sq.sqrt (by positivity)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    convert h using 1
    rw [← hvdef, mul_div_mul_left _ _ two_ne_zero]
  have hinv : HasDerivAt (fun s => ‖gaussianKernelField w hw xt c (γ s)‖⁻¹)
      (-(inner ℝ v a / ‖v‖) / ‖v‖ ^ 2) t := hn.inv hvne
  have hsmul : HasDerivAt
      (fun s => ‖gaussianKernelField w hw xt c (γ s)‖⁻¹ • gaussianKernelField w hw xt c (γ s))
      (‖v‖⁻¹ • a + (-(inner ℝ v a / ‖v‖) / ‖v‖ ^ 2) • v) t := hinv.smul hu
  convert hsmul using 1
  rw [real_inner_self_eq_norm_sq]
  match_scalars <;> field_simp

/-- **Curl of a Gaussian-kernel vector field in dimension 3.** Let $w > 0$, let
$\tilde x_1, \dots, \tilde x_m \in \mathbb R^3$ be control points and
$c_1, \dots, c_m \in \mathbb R^3$ coefficient vectors, let
$f(x) = \sum_j \exp(-w \lVert x - \tilde x_j \rVert^2) c_j$, and let $J_{a b}$ be the entries of its
Jacobian at a point $x$, the derivative of the $a$-th component of $f$ in the $b$-th coordinate
direction, with coordinates numbered $0, 1, 2$. The curl $\nabla \times f$ at $x$, whose components
$J_{2 1} - J_{1 2}$, $J_{0 2} - J_{2 0}$ and $J_{1 0} - J_{0 1}$ are twice the entries of the
antisymmetric part $\frac{1}{2}(J - J^{\top})$ of $J$, is

$$\nabla \times f(x) = -2 w \sum_{j=1}^{m} \Gamma(x, \tilde x_j) \, (x - \tilde x_j) \times c_j,$$

with $\Gamma(x, \tilde x) = \exp(-w \lVert x - \tilde x \rVert^2)$ and $\times$ the cross product.

Source: as stated on the repository page [Jacobian, acceleration and curvature of a
Gaussian-kernel vector field](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/differential-geometry-of-single-cell-vector-fields/jacobian-acceleration-and-curvature-of-a-gaussian-kernel-vector-field.md),
which credits [X. Qiu, Y. Zhang, J. D. Martin-Rufino, C. Weng, S. Hosseinzadeh, D. Yang,
A. N. Pogson, M. Y. Hein, K. H. J. Min, L. Wang, et al., *Mapping transcriptomic vector fields of
single cells* (STAR Methods, *Differential geometry analysis of the reconstructed single-cell
vector field* and *Vector Field Reconstruction in the Reproducing Kernel Hilbert
Space*)][qiu2022mapping] (not read; unverified). -/
theorem curl (w : ℝ) (hw : 0 < w) (xt c : Fin m → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (J : Fin 3 → Fin 3 → ℝ)
    (hJ : ∀ a b, J a b = fderiv ℝ (gaussianKernelField w hw xt c) x (EuclideanSpace.single b 1) a) :
    ![J 2 1 - J 1 2, J 0 2 - J 2 0, J 1 0 - J 0 1] =
      (-2 * w) • ∑ j, Real.exp (-(w * ‖x - xt j‖ ^ 2)) • crossProduct (⇑(x - xt j)) (⇑(c j)) := by
  have hE := fderiv_single_apply w hw xt c x
  funext a
  fin_cases a <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
      hJ, hE, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, cross_apply]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **Jacobian in gene space.** Let $w > 0$, let $\tilde x_1, \dots, \tilde x_m \in \mathbb R^k$ be
control points and $c_1, \dots, c_m \in \mathbb R^k$ coefficient vectors, let
$f(x) = \sum_j \exp(-w \lVert x - \tilde x_j \rVert^2) c_j$ with Jacobian $J$, and let
$Q : \mathbb R^k \to \mathbb R^d$ be linear, with adjoint $Q^{\top}$ (the transpose of its matrix);
the page takes for $Q$ the $d \times k$ matrix of $k$ orthonormal principal axes of a
$d$-gene space, so that $z = Q^{\top} x$ are the coordinates in which $f$ is learned. Then the
gene-space field $x \mapsto Q f(Q^{\top} x)$ has at every $x \in \mathbb R^d$ the Jacobian

$$G = Q \, J(Q^{\top} x) \, Q^{\top},$$

for every linear $Q$, orthonormal columns or not.

Source: as stated on the repository page [Jacobian, acceleration and curvature of a
Gaussian-kernel vector field](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/differential-geometry-of-single-cell-vector-fields/jacobian-acceleration-and-curvature-of-a-gaussian-kernel-vector-field.md),
which credits [X. Qiu, Y. Zhang, J. D. Martin-Rufino, C. Weng, S. Hosseinzadeh, D. Yang,
A. N. Pogson, M. Y. Hein, K. H. J. Min, L. Wang, et al., *Mapping transcriptomic vector fields of
single cells* (STAR Methods, *Differential geometry analysis of the reconstructed single-cell
vector field* and *Vector Field Reconstruction in the Reproducing Kernel Hilbert
Space*)][qiu2022mapping] (not read; unverified). -/
theorem gene_space {d : ℕ} (w : ℝ) (hw : 0 < w) (xt c : Fin m → EuclideanSpace ℝ (Fin k))
    (Q : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y => Q (gaussianKernelField w hw xt c (ContinuousLinearMap.adjoint Q y)))
      (Q.comp ((fderiv ℝ (gaussianKernelField w hw xt c) (ContinuousLinearMap.adjoint Q x)).comp
        (ContinuousLinearMap.adjoint Q))) x := by
  have hf := (hasFDerivAt_field w hw xt c
    (ContinuousLinearMap.adjoint Q x)).differentiableAt.hasFDerivAt
  exact Q.hasFDerivAt.comp x (hf.comp x (ContinuousLinearMap.adjoint Q).hasFDerivAt)

-- The trace of a real square matrix is the sum of the real parts of the roots, counted with
-- multiplicity, of the characteristic polynomial of its complexification.
private theorem trace_eq_sum_re_roots {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    A.trace = ((A.map (algebraMap ℝ ℂ)).charpoly.roots.map Complex.re).sum := by
  have h : ((A.trace : ℝ) : ℂ) = (A.map (algebraMap ℝ ℂ)).trace := by
    simp [Matrix.trace, Matrix.map_apply]
  rw [Matrix.trace_eq_sum_roots_charpoly (A.map (algebraMap ℝ ℂ))] at h
  have := congrArg Complex.re h
  rw [Complex.ofReal_re] at this
  have hre : ∀ s : Multiset ℂ, s.sum.re = (s.map Complex.re).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih => simp [ih]
  rw [this, hre]

/-- **Trace at a hyperbolic attracting fixed point.** Let $A$ be a real $k \times k$ matrix with
$k \ge 1$, such as the Jacobian of a vector field at a fixed point, and suppose every complex
eigenvalue of $A$ has negative real part, as at a hyperbolic attracting fixed point. Then
$\operatorname{tr} A < 0$: the trace is the sum of the eigenvalues, counted with multiplicity, so
the divergence of the field at such a point is negative.

Source: as stated on the repository page [Jacobian, acceleration and curvature of a
Gaussian-kernel vector field](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/differential-geometry-of-single-cell-vector-fields/jacobian-acceleration-and-curvature-of-a-gaussian-kernel-vector-field.md),
which credits [X. Qiu, Y. Zhang, J. D. Martin-Rufino, C. Weng, S. Hosseinzadeh, D. Yang,
A. N. Pogson, M. Y. Hein, K. H. J. Min, L. Wang, et al., *Mapping transcriptomic vector fields of
single cells* (STAR Methods, *Differential geometry analysis of the reconstructed single-cell
vector field* and *Vector Field Reconstruction in the Reproducing Kernel Hilbert
Space*)][qiu2022mapping] (not read; unverified). -/
theorem trace_neg_of_forall_re_neg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re < 0) :
    A.trace < 0 := by
  rw [trace_eq_sum_re_roots]
  have hcard : (A.map (algebraMap ℝ ℂ)).charpoly.roots.card = Fintype.card ι := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]
  have hs : (A.map (algebraMap ℝ ℂ)).charpoly.roots ≠ ∅ := by
    intro h0
    rw [Multiset.empty_eq_zero] at h0
    rw [h0, Multiset.card_zero] at hcard
    exact Fintype.card_ne_zero hcard.symm
  have hneg : ∀ μ ∈ (A.map (algebraMap ℝ ℂ)).charpoly.roots, μ.re < 0 :=
    fun μ hμ => hA μ ((Matrix.mem_spectrum_iff_isRoot_charpoly).2
      ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).1 hμ))
  calc ((A.map (algebraMap ℝ ℂ)).charpoly.roots.map Complex.re).sum
      < ((A.map (algebraMap ℝ ℂ)).charpoly.roots.map fun _ => (0 : ℝ)).sum :=
        Multiset.sum_lt_sum_of_nonempty hs hneg
    _ = 0 := by simp

/-- **Trace at a stable fixed point.** Let $f : \mathbb R^k \to \mathbb R^k$ be a continuously
differentiable vector field with a fixed point $x^{\star}$, $f(x^{\star}) = 0$, and Jacobian matrix
$A$ there, and suppose $x^{\star}$ is stable: for every $\varepsilon > 0$ there is $\delta > 0$ such
that every solution of $\dot x = f(x)$ on an interval $[0, T]$ starting within $\delta$ of
$x^{\star}$ stays within $\varepsilon$ of it, distances being measured in the maximum norm. Every
attracting fixed point that is also stable, an asymptotically stable one, is such a point. Then
$\operatorname{tr} A \le 0$, so the divergence of the field at such a point is nonpositive. The
proof uses the linearized instability theorem of this library.

Source: as stated on the repository page [Jacobian, acceleration and curvature of a
Gaussian-kernel vector field](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/differential-geometry-of-single-cell-vector-fields/jacobian-acceleration-and-curvature-of-a-gaussian-kernel-vector-field.md),
which credits [X. Qiu, Y. Zhang, J. D. Martin-Rufino, C. Weng, S. Hosseinzadeh, D. Yang,
A. N. Pogson, M. Y. Hein, K. H. J. Min, L. Wang, et al., *Mapping transcriptomic vector fields of
single cells* (STAR Methods, *Differential geometry analysis of the reconstructed single-cell
vector field* and *Vector Field Reconstruction in the Reproducing Kernel Hilbert
Space*)][qiu2022mapping] (not read; unverified). -/
theorem trace_nonpos_of_stable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ι → ℝ}
    {xstar : ι → ℝ} {A : Matrix ι ι ℝ} (hf : f xstar = 0) (hfC1 : ContDiff ℝ 1 f)
    (hfA : HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) xstar)
    (hstable : ∀ ε > 0, ∃ δ > 0, ∀ x₀ : ι → ℝ, ‖x₀ - xstar‖ < δ → ∀ T : ℝ, 0 ≤ T →
      ∀ x : ℝ → ι → ℝ, x 0 = x₀ → (∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t)) t) →
        ‖x T - xstar‖ < ε) :
    A.trace ≤ 0 := by
  -- If the trace were positive, some eigenvalue would have positive real part, since the trace is
  -- the sum of the real parts of the roots of the characteristic polynomial
  -- (`Matrix.trace_eq_sum_roots_charpoly`); then Lyapunov's indirect method
  -- (`MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt`) would make
  -- `xstar` unstable.
  by_contra hpos
  have hpos' : 0 < A.trace := lt_of_not_ge hpos
  rw [trace_eq_sum_re_roots] at hpos'
  obtain ⟨μ, hμ, hμre⟩ : ∃ μ ∈ (A.map (algebraMap ℝ ℂ)).charpoly.roots, 0 < μ.re := by
    by_contra hall
    have hall' : ∀ μ ∈ (A.map (algebraMap ℝ ℂ)).charpoly.roots, μ.re ≤ 0 :=
      fun μ hμ => not_lt.mp fun h => hall ⟨μ, hμ, h⟩
    have hle : ∀ s : Multiset ℂ, (∀ μ ∈ s, μ.re ≤ 0) → (s.map Complex.re).sum ≤ 0 := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons z s ih =>
        intro hs
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have h1 := hs z (Multiset.mem_cons_self z s)
        have h2 := ih fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ)
        linarith
    linarith [hle _ hall']
  obtain ⟨ε, hε, hunst⟩ :=
    MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt hf hfC1 hfA
      ⟨μ, (Matrix.mem_spectrum_iff_isRoot_charpoly).2
        ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).1 hμ), hμre⟩
  obtain ⟨δ, hδ, hst⟩ := hstable ε hε
  obtain ⟨x₀, hx₀, T, hT, x, hx0, hsol, hfar⟩ := hunst δ hδ
  exact absurd (hst x₀ hx₀ T hT x hx0 hsol) (not_lt.mpr hfar)

/-- **Negative divergence does not imply attraction.** There is a linear vector field
$f(x) = A x$ on $\mathbb R^2$ whose divergence $\operatorname{tr} A$ is negative while its fixed
point $0$ is not attracting: for every $\delta > 0$ some solution of $\dot x = A x$ starts within
$\delta$ of $0$, in the maximum norm, and does not converge to $0$. Here
$A = \operatorname{diag}(-2, 1)$, a saddle with one strongly contracting and one weakly expanding
direction, of trace $-1$.

Source: as stated on the repository page [Jacobian, acceleration and curvature of a
Gaussian-kernel vector field](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/differential-geometry-of-single-cell-vector-fields/jacobian-acceleration-and-curvature-of-a-gaussian-kernel-vector-field.md),
which credits [X. Qiu, Y. Zhang, J. D. Martin-Rufino, C. Weng, S. Hosseinzadeh, D. Yang,
A. N. Pogson, M. Y. Hein, K. H. J. Min, L. Wang, et al., *Mapping transcriptomic vector fields of
single cells* (STAR Methods, *Differential geometry analysis of the reconstructed single-cell
vector field* and *Vector Field Reconstruction in the Reproducing Kernel Hilbert
Space*)][qiu2022mapping] (not read; unverified). -/
theorem exists_trace_neg_not_attracting :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.trace < 0 ∧ ∀ δ > 0, ∃ x : ℝ → Fin 2 → ℝ, ‖x 0‖ < δ ∧
      (∀ t, HasDerivAt x (A.mulVec (x t)) t) ∧ ¬ Tendsto x atTop (𝓝 0) := by
  refine ⟨!![-2, 0; 0, 1], by simp [Matrix.trace, Fin.sum_univ_two], fun δ hδ => ?_⟩
  refine ⟨fun t => ![0, δ / 2 * Real.exp t], ?_, fun t => ?_, fun hlim => ?_⟩
  · rw [pi_norm_lt_iff hδ]
    intro i
    fin_cases i <;> simp [abs_of_pos hδ] <;> linarith
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hasDerivAt_const t (0 : ℝ)
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        (Real.hasDerivAt_exp t).const_mul (δ / 2)
  · have h1 : Tendsto (fun t => δ / 2 * Real.exp t) atTop (𝓝 0) := by
      have h := ((continuous_apply (1 : Fin 2)).tendsto 0).comp hlim
      simpa [Function.comp_def] using h
    exact not_tendsto_nhds_of_tendsto_atTop
      (Real.tendsto_exp_atTop.const_mul_atTop (by linarith)) 0 h1

end Domains.Biology.SystemsBiology.GaussianKernelVectorField
