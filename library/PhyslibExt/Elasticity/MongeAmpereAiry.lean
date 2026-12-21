/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Monge–Ampère bracket and Airy stress function

Two second-order differential operators on functions of the plane.

## i. Overview

A function on the plane is a map `ℝ × ℝ → ℝ`, with coordinates $(x, y)$. Its second partial
derivatives at a point $p$ are the values of its second Fréchet derivative at $p$ on the
coordinate directions $e_x = (1, 0)$ and $e_y = (0, 1)$:
$u_{xx} = D^2u(p)(e_x, e_x)$, $u_{yy} = D^2u(p)(e_y, e_y)$ and $u_{xy} = D^2u(p)(e_x, e_y)$.
Here $D^2u(p)$ is the derivative at $p$ of $q \mapsto Du(q)$, and a derivative that does not exist
is taken to be $0$.

The Monge–Ampère bracket of two functions is
$[u, v] = u_{xx} v_{yy} + u_{yy} v_{xx} - 2 u_{xy} v_{xy}$, and the Airy stress tensor
$\sigma(\Phi)$ of a potential $\Phi$ is the symmetric matrix with entries $\sigma_{xx} = \Phi_{yy}$,
$\sigma_{yy} = \Phi_{xx}$ and $\sigma_{xy} = \sigma_{yx} = -\Phi_{xy}$.

Everything here is proved; there are no model assumptions. The linearity of the bracket and the
determinant and adjugate identities assume that the functions are twice continuously
differentiable near the point, and the divergence identity that the potential is three times
continuously differentiable near it; the symmetry statements and the formula for half the bracket
of a function with itself assume nothing.

## ii. Key results

* `mongeAmpereBracket_comm`, `mongeAmpereBracket_linear_left`,
  `mongeAmpereBracket_linear_right`: the bracket is symmetric, and linear in each argument for
  functions that are twice continuously differentiable near the point.
* `mongeAmpereBracket_self_div_two`, `mongeAmpereBracket_self_div_two_eq_det`: half the bracket
  of a function $w$ with itself is $w_{xx} w_{yy} - w_{xy}^2$, in terms of the second partial
  derivatives of $w$, and this is the determinant of its Hessian matrix.
* `airyStress_transpose`, `airyStress_eq_adjugate`: the Airy stress tensor $\sigma(\Phi)$ is
  symmetric, and it is the adjugate of the Hessian matrix of the potential $\Phi$.
* `airyStress_div_eq_zero`: the Airy stress tensor of a potential that is three times
  continuously differentiable near a point has zero divergence there.

## iii. Table of contents

* A. The Monge–Ampère bracket
* B. The Airy stress tensor

## iv. References

The statements are proved here; no source is cited.
-/

@[expose] public section

open Filter Topology

namespace Elasticity.MongeAmpereAiry

/-! ## A. The Monge–Ampère bracket -/

/-- **Monge–Ampère bracket.** The Monge–Ampère bracket of two functions $u, v$ on the plane, with
coordinates $(x, y)$, is the function
$$[u, v] = u_{xx} v_{yy} + u_{yy} v_{xx} - 2 u_{xy} v_{xy},$$
where $u_{xx}$, $u_{yy}$ and $u_{xy}$ are the second partial derivatives of $u$ at the point: the
second derivative $D^2u(p)$ of $u$ there, the derivative at $p$ of $q \mapsto Du(q)$, evaluated on
the coordinate directions $e_x = (1, 0)$ and $e_y = (0, 1)$, with $u_{xy}$ evaluated on $e_x$ and
then $e_y$; and likewise for $v$. A derivative that does not exist is taken to be $0$.

Source: derived here. -/
noncomputable def mongeAmpereBracket (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ u) p (1, 0) (1, 0) * fderiv ℝ (fderiv ℝ v) p (0, 1) (0, 1) +
    fderiv ℝ (fderiv ℝ u) p (0, 1) (0, 1) * fderiv ℝ (fderiv ℝ v) p (1, 0) (1, 0) -
    2 * (fderiv ℝ (fderiv ℝ u) p (1, 0) (0, 1) * fderiv ℝ (fderiv ℝ v) p (1, 0) (0, 1))

/-- **The Monge–Ampère bracket is symmetric.** For all functions $u, v$ on the plane, their
Monge–Ampère bracket satisfies $[u, v] = [v, u]$ at every point.

Source: derived here. -/
lemma mongeAmpereBracket_comm (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    mongeAmpereBracket u v p = mongeAmpereBracket v u p := by
  unfold mongeAmpereBracket
  ring

/-- The second derivative of a linear combination of two functions that are twice continuously
differentiable near a point is the same combination of their second derivatives. -/
private lemma fderiv_fderiv_linear {u u' : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p)
    (hu' : ContDiffAt ℝ 2 u' p) (a b : ℝ) :
    fderiv ℝ (fderiv ℝ fun q ↦ a * u q + b * u' q) p =
      a • fderiv ℝ (fderiv ℝ u) p + b • fderiv ℝ (fderiv ℝ u') p := by
  have hev : fderiv ℝ (fun q ↦ a * u q + b * u' q) =ᶠ[𝓝 p]
      fun q ↦ a • fderiv ℝ u q + b • fderiv ℝ u' q := by
    filter_upwards [hu.eventually (by simp), hu'.eventually (by simp)] with q hq hq'
    have hd := hq.differentiableAt (by simp)
    have hd' := hq'.differentiableAt (by simp)
    rw [fderiv_fun_add (hd.const_mul a) (hd'.const_mul b), fderiv_const_mul hd,
      fderiv_const_mul hd']
  have h1 : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1' : DifferentiableAt ℝ (fderiv ℝ u') p :=
    (hu'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun q ↦ a • fderiv ℝ u q) p := h1.const_smul a
  have h2' : DifferentiableAt ℝ (fun q ↦ b • fderiv ℝ u' q) p := h1'.const_smul b
  rw [hev.fderiv_eq, fderiv_fun_add h2 h2', fderiv_fun_const_smul h1, fderiv_fun_const_smul h1']

/-- **The Monge–Ampère bracket is linear in its first argument.** If $u$ and $u'$ are twice
continuously differentiable near a point $p$ of the plane, then for all real $a, b$ and every
function $v$, $[a u + b u', v] = a [u, v] + b [u', v]$ at $p$.

Source: derived here. -/
lemma mongeAmpereBracket_linear_left {u u' : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p)
    (hu' : ContDiffAt ℝ 2 u' p) (a b : ℝ) (v : ℝ × ℝ → ℝ) :
    mongeAmpereBracket (fun q ↦ a * u q + b * u' q) v p =
      a * mongeAmpereBracket u v p + b * mongeAmpereBracket u' v p := by
  unfold mongeAmpereBracket
  rw [fderiv_fderiv_linear hu hu' a b]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- **The Monge–Ampère bracket is linear in its second argument.** If $v$ and $v'$ are twice
continuously differentiable near a point $p$ of the plane, then for all real $a, b$ and every
function $u$, $[u, a v + b v'] = a [u, v] + b [u, v']$ at $p$.

Source: derived here. -/
lemma mongeAmpereBracket_linear_right (u : ℝ × ℝ → ℝ) {v v' : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hv : ContDiffAt ℝ 2 v p) (hv' : ContDiffAt ℝ 2 v' p) (a b : ℝ) :
    mongeAmpereBracket u (fun q ↦ a * v q + b * v' q) p =
      a * mongeAmpereBracket u v p + b * mongeAmpereBracket u v' p := by
  rw [mongeAmpereBracket_comm, mongeAmpereBracket_linear_left hv hv' a b,
    mongeAmpereBracket_comm v, mongeAmpereBracket_comm v']

/-- **Half the bracket of a function with itself.** For every function $w$ on the plane, half its
Monge–Ampère bracket with itself is $\frac{1}{2}[w, w] = w_{xx} w_{yy} - w_{xy}^2$ at every point,
where $w_{xx}$, $w_{yy}$ and $w_{xy}$ are the second partial derivatives of $w$ there, as in the
bracket.

Source: derived here. -/
lemma mongeAmpereBracket_self_div_two (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    mongeAmpereBracket w w p / 2 =
      fderiv ℝ (fderiv ℝ w) p (1, 0) (1, 0) * fderiv ℝ (fderiv ℝ w) p (0, 1) (0, 1) -
        fderiv ℝ (fderiv ℝ w) p (1, 0) (0, 1) ^ 2 := by
  unfold mongeAmpereBracket
  ring

/-- **Half the bracket of a function with itself is its Hessian determinant.** If $w$ is twice
continuously differentiable near a point $p$ of the plane, then half its Monge–Ampère bracket with
itself, $\frac{1}{2}[w, w]$, is at $p$ the determinant of the Hessian matrix $D^2 w(p)$, the
$2 \times 2$ matrix of the second partial derivatives of $w$ at $p$.

Source: derived here. -/
lemma mongeAmpereBracket_self_div_two_eq_det {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hw : ContDiffAt ℝ 2 w p) :
    mongeAmpereBracket w w p / 2 =
      (!![fderiv ℝ (fderiv ℝ w) p (1, 0) (1, 0), fderiv ℝ (fderiv ℝ w) p (1, 0) (0, 1);
        fderiv ℝ (fderiv ℝ w) p (0, 1) (1, 0), fderiv ℝ (fderiv ℝ w) p (0, 1) (0, 1)]).det := by
  rw [mongeAmpereBracket_self_div_two, Matrix.det_fin_two_of,
    (hw.isSymmSndFDerivAt (by simp)) (0, 1) (1, 0)]
  ring

/-! ## B. The Airy stress tensor -/

/-- **Airy stress tensor.** The Airy stress tensor $\sigma(\Phi)$ of a potential $\Phi$ on the
plane, with coordinates $(x, y)$, is the $2 \times 2$ matrix
$$\sigma(\Phi) = \begin{pmatrix} \Phi_{yy} & -\Phi_{xy} \\ -\Phi_{xy} & \Phi_{xx} \end{pmatrix},$$
that is, $\sigma_{xx} = \Phi_{yy}$, $\sigma_{yy} = \Phi_{xx}$ and
$\sigma_{xy} = \sigma_{yx} = -\Phi_{xy}$, where $\Phi_{xx}$, $\Phi_{yy}$ and $\Phi_{xy}$ are the
second partial derivatives at the point: the second derivative $D^2\Phi(p)$ of $\Phi$ there, the
derivative at $p$ of $q \mapsto D\Phi(q)$, evaluated on the coordinate directions $e_x = (1, 0)$
and $e_y = (0, 1)$, with $\Phi_{xy}$ evaluated on $e_x$ and then $e_y$. A derivative that does not
exist is taken to be $0$.

Source: derived here. -/
noncomputable def airyStress (Φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![fderiv ℝ (fderiv ℝ Φ) p (0, 1) (0, 1), -fderiv ℝ (fderiv ℝ Φ) p (1, 0) (0, 1);
    -fderiv ℝ (fderiv ℝ Φ) p (1, 0) (0, 1), fderiv ℝ (fderiv ℝ Φ) p (1, 0) (1, 0)]

/-- **The Airy stress tensor is symmetric.** For every potential $\Phi$ on the plane and every
point $p$, the Airy stress tensor $\sigma(\Phi)(p)$ equals its transpose.

Source: derived here. -/
lemma airyStress_transpose (Φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (airyStress Φ p).transpose = airyStress Φ p := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- **The Airy stress tensor is the adjugate of the Hessian.** If $\Phi$ is twice continuously
differentiable near a point $p$ of the plane, then the Airy stress tensor $\sigma(\Phi)(p)$ is the
adjugate of the Hessian matrix $D^2\Phi(p)$, the $2 \times 2$ matrix of the second partial
derivatives of $\Phi$ at $p$.

Source: derived here. -/
lemma airyStress_eq_adjugate {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hΦ : ContDiffAt ℝ 2 Φ p) :
    airyStress Φ p =
      Matrix.adjugate
        !![fderiv ℝ (fderiv ℝ Φ) p (1, 0) (1, 0), fderiv ℝ (fderiv ℝ Φ) p (1, 0) (0, 1);
          fderiv ℝ (fderiv ℝ Φ) p (0, 1) (1, 0), fderiv ℝ (fderiv ℝ Φ) p (0, 1) (0, 1)] := by
  rw [Matrix.adjugate_fin_two_of, airyStress, (hΦ.isSymmSndFDerivAt (by simp)) (0, 1) (1, 0)]

/-- The derivative, in a direction $a$, of an entry $q \mapsto D^2\Phi(q)(b, c)$ of the second
derivative is the third derivative evaluated on $a$, $b$ and $c$. -/
private lemma fderiv_fderiv_fderiv_apply {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ Φ)) p) (a b c : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ (fderiv ℝ Φ) q b c) p a =
      fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) p a b c := by
  have hg : DifferentiableAt ℝ (fun q ↦ fderiv ℝ (fderiv ℝ Φ) q b) p :=
    hD.clm_apply (differentiableAt_const b)
  rw [fderiv_clm_apply hg (differentiableAt_const c),
    fderiv_clm_apply hD (differentiableAt_const b)]
  simp

/-- **The Airy stress tensor is divergence free.** If $\Phi$ is three times continuously
differentiable near a point $p$ of the plane, then at $p$
$$\partial_x \sigma_{xx} + \partial_y \sigma_{xy} = 0 \quad\text{and}\quad
\partial_x \sigma_{yx} + \partial_y \sigma_{yy} = 0,$$
where $\sigma = \sigma(\Phi)$ is the Airy stress tensor; that is, $\nabla \cdot \sigma(\Phi) = 0$
at $p$.

Source: derived here. -/
theorem airyStress_div_eq_zero {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hΦ : ContDiffAt ℝ 3 Φ p) :
    fderiv ℝ (fun q ↦ airyStress Φ q 0 0) p (1, 0) +
        fderiv ℝ (fun q ↦ airyStress Φ q 0 1) p (0, 1) = 0 ∧
      fderiv ℝ (fun q ↦ airyStress Φ q 1 0) p (1, 0) +
        fderiv ℝ (fun q ↦ airyStress Φ q 1 1) p (0, 1) = 0 := by
  have h2 : ContDiffAt ℝ 2 (fderiv ℝ Φ) p := hΦ.fderiv_right (by norm_num)
  have hD : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ Φ)) p :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  -- the third derivative is symmetric in its first two directions ...
  have hsym₁ (a b c : ℝ × ℝ) : fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) p a b c =
      fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) p b a c := by
    rw [(h2.isSymmSndFDerivAt (by simp)) a b]
  -- ... and in its last two, since the second derivative is symmetric near `p`
  have hsym₂ (a b c : ℝ × ℝ) : fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) p a b c =
      fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) p a c b := by
    rw [← fderiv_fderiv_fderiv_apply hD, ← fderiv_fderiv_fderiv_apply hD]
    congr 1
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hΦ.eventually (by simp)] with q hq
    exact (hq.isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField])) b c
  have e₀₀ : (fun q ↦ airyStress Φ q 0 0) = fun q ↦ fderiv ℝ (fderiv ℝ Φ) q (0, 1) (0, 1) := rfl
  have e₀₁ : (fun q ↦ airyStress Φ q 0 1) =
      fun q ↦ -fderiv ℝ (fderiv ℝ Φ) q (1, 0) (0, 1) := rfl
  have e₁₀ : (fun q ↦ airyStress Φ q 1 0) =
      fun q ↦ -fderiv ℝ (fderiv ℝ Φ) q (1, 0) (0, 1) := rfl
  have e₁₁ : (fun q ↦ airyStress Φ q 1 1) = fun q ↦ fderiv ℝ (fderiv ℝ Φ) q (1, 0) (1, 0) := rfl
  rw [e₀₀, e₀₁, e₁₀, e₁₁, fderiv_fun_neg]
  simp only [neg_apply, fderiv_fderiv_fderiv_apply hD]
  constructor
  · rw [hsym₁ (0, 1) (1, 0)]
    ring
  · rw [hsym₁ (0, 1) (1, 0), hsym₂ (1, 0) (0, 1) (1, 0)]
    ring

end Elasticity.MongeAmpereAiry
