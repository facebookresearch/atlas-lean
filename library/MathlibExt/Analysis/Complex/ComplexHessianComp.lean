/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.ComplexHessian
public import MathlibExt.Analysis.Complex.ContDiffOnPi
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The complex Hessian under a holomorphic change of variables

For a holomorphic map `f` between open subsets of `ℂⁿ` and a real function `r` of class `C²`, the
complex Hessian of `r ∘ f` at `z` is obtained from that of `r` at `f z` by the complex derivative
matrix `D` of `f` at `z`: with `H_r` the transpose of `complexHessian r`, whose entries are the
mixed derivatives `r_{z̄ⱼ zₖ}`, one has `H_{r ∘ f}(z) = D* H_r(f z) D`.

## Main results

* `MetaMathlibExt.complexHessian_comp`:
  `(complexHessian (r ∘ f) z)ᵀ = Dᴴ (complexHessian r (f z))ᵀ D`.

## Implementation notes

The second-order chain rule writes the real Hessian of `r ∘ f` as the real Hessian of `r` on the
images of the derivative of `f`, plus the derivative of `r` applied to the second derivative of
`f`. That second derivative is complex bilinear, as `f` is holomorphic, so it drops out of the
combination defining the complex Hessian. The rest is the form
`(a, b) ↦ (D²r(a, b) + D²r(i a, i b) + i (D²r(a, i b) - D²r(i a, b))) / 4`, which is linear in `a`
and conjugate linear in `b`, evaluated on the columns of `D`.

The identity needs neither an inverse of `f` nor a condition on the differential of `r`, and only
two derivatives of `r`, so `complexHessian_comp` asks only that `f` be holomorphic and `r` be of
class `C²`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex Set Filter Topology Matrix ContinuousLinearMap
open scoped ContDiff

variable {n : ℕ}

/- The form `(a, b) ↦ (Q(a, b) + Q(i a, i b) + i (Q(a, i b) - Q(i a, b))) / 4` attached to a real
bilinear form `Q` on `ℂⁿ`; at basis vectors it gives the complex Hessian. -/
private noncomputable def hermForm
    (Q : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ)
    (a b : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ((Q a b + Q (I • a) (I • b) : ℝ) + ((Q a (I • b) - Q (I • a) b : ℝ) : ℂ) * I) / 4

private theorem smul_eq_re_add_im (c : ℂ) (a : EuclideanSpace ℂ (Fin n)) :
    c • a = c.re • a + c.im • (I • a) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

private theorem I_smul_smul_eq (c : ℂ) (a : EuclideanSpace ℂ (Fin n)) :
    I • (c • a) = c.re • (I • a) - c.im • a := by
  rw [smul_eq_re_add_im c a, smul_add, smul_comm I c.re a, smul_comm I c.im (I • a), smul_smul I I,
    I_mul_I, neg_one_smul, smul_neg, ← sub_eq_add_neg]

private theorem hermForm_smul_left
    (Q : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) (c : ℂ)
    (a b : EuclideanSpace ℂ (Fin n)) : hermForm Q (c • a) b = c * hermForm Q a b := by
  simp only [hermForm, I_smul_smul_eq]
  rw [smul_eq_re_add_im c a]
  apply Complex.ext <;>
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
      Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    ring

private theorem hermForm_smul_right
    (Q : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) (c : ℂ)
    (a b : EuclideanSpace ℂ (Fin n)) :
    hermForm Q a (c • b) = (starRingEnd ℂ) c * hermForm Q a b := by
  simp only [hermForm, I_smul_smul_eq]
  rw [smul_eq_re_add_im c b]
  apply Complex.ext <;>
    simp only [map_add, map_sub, map_smul, smul_eq_mul, Complex.div_re, Complex.div_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im] <;>
    ring

/- `hermForm Q` as a sesquilinear form: linear in the first argument and conjugate linear in the
second. -/
private noncomputable def hermFormₛₗ
    (Q : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (hermForm Q)
    (fun a₁ a₂ b => by
      simp only [hermForm, smul_add, map_add, add_apply]
      push_cast
      ring)
    (fun c a b => hermForm_smul_left Q c a b)
    (fun a b₁ b₂ => by
      simp only [hermForm, smul_add, map_add]
      push_cast
      ring)
    (fun c a b => hermForm_smul_right Q c a b)

/- A holomorphic map on an open subset of `ℂⁿ` is complex `C²` there. -/
private theorem contDiffAt_two_of_differentiableOn {V : Set (EuclideanSpace ℂ (Fin n))}
    (hV : IsOpen V) {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableOn ℂ f V) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ V) :
    ContDiffAt ℂ 2 f z := by
  let e := EuclideanSpace.equiv (Fin n) ℂ
  have hU : IsOpen (e.symm ⁻¹' V) := hV.preimage e.symm.continuous
  have hg : DifferentiableOn ℂ (f ∘ e.symm) (e.symm ⁻¹' V) :=
    hf.comp e.symm.differentiableOn fun x hx => hx
  have hsm := (contDiffOn_infty.1 (Complex.contDiffOn_infty_of_differentiableOn_pi hU hg) 2).comp
    e.contDiff.contDiffOn (s := V) fun x hx => by simpa using hx
  have hfe : (f ∘ e.symm) ∘ e = f := by
    funext x
    simp
  rw [hfe] at hsm
  exact hsm.contDiffAt (hV.mem_nhds hz)

/-- **Complex Hessian under a holomorphic change of variables.** Let $V, V' \subseteq \mathbb{C}^n$
be open, let $f : \mathbb{C}^n \to \mathbb{C}^n$ be holomorphic on $V$ with $f(V) \subseteq V'$,
and let $r : \mathbb{C}^n \to \mathbb{R}$ be of class $C^2$ on $V'$. For a function $u$ of class
$C^2$ near a point $w$, write $H_u(w) = \bigl(u_{\bar z_j z_k}(w)\bigr)_{jk}$ for its complex
Hessian, the matrix of the mixed derivatives
$u_{\bar z_j z_k} = \partial^2 u / \partial \bar z_j \partial z_k$. Let $z \in V$ and let $D$ be
the matrix of the complex derivative of $f$ at $z$, with entries
$D_{lj} = \partial f_l / \partial z_j(z)$. Then
$$H_{r \circ f}(z) = D^* H_r(f(z)) D,$$
where $D^*$ is the conjugate transpose of $D$. In particular, this holds for a biholomorphism
$f : V \to V'$ between domains and a smooth $r$ with nonvanishing differential.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§2.3, pp. 70–72)
(not read; unverified)][lebl2026scv]. The source states this for a biholomorphism between domains
and a smooth $r$ with nonvanishing differential; the general holomorphic, $C^2$ case is derived
here. -/
theorem complexHessian_comp {V V' : Set (EuclideanSpace ℂ (Fin n))} (hV : IsOpen V)
    (hV' : IsOpen V') {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableOn ℂ f V) (hfV : MapsTo f V V') {r : EuclideanSpace ℂ (Fin n) → ℝ}
    (hr : ContDiffOn ℝ 2 r V') {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ V)
    {D' : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)} (hD : HasFDerivAt f D' z) :
    let D : Matrix (Fin n) (Fin n) ℂ := fun l j => D' (EuclideanSpace.single j 1) l
    (complexHessian (r ∘ f) z)ᵀ = Dᴴ * (complexHessian r (f z))ᵀ * D := by
  intro D
  set w := f z
  -- regularity
  have hf2 : ContDiffAt ℂ 2 f z := contDiffAt_two_of_differentiableOn hV hf hz
  have hfR2 : ContDiffAt ℝ 2 f z := hf2.restrict_scalars ℝ
  have hr2 : ContDiffAt ℝ 2 r w := hr.contDiffAt (hV'.mem_nhds (hfV hz))
  have hfC : ∀ x ∈ V, DifferentiableAt ℂ f x := fun x hx => (hf x hx).differentiableAt
    (hV.mem_nhds hx)
  have hrd : ∀ y ∈ V', DifferentiableAt ℝ r y := fun y hy =>
    (hr.contDiffAt (hV'.mem_nhds hy)).differentiableAt (by norm_num)
  -- the second-order chain rule
  have hev : fderiv ℝ (r ∘ f) =ᶠ[𝓝 z] fun x => (fderiv ℝ r (f x)).comp (fderiv ℝ f x) := by
    filter_upwards [hV.mem_nhds hz] with x hx
    exact fderiv_comp x (hrd (f x) (hfV hx)) ((hfC x hx).restrictScalars ℝ)
  have hc : HasFDerivAt (fun x => fderiv ℝ r (f x))
      ((fderiv ℝ (fderiv ℝ r) w).comp (fderiv ℝ f z)) z :=
    ((hr2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp z
      ((hfC z hz).restrictScalars ℝ).hasFDerivAt
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hfR2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hH := ((hc.clm_comp hd).congr_of_eventuallyEq hev).fderiv
  -- the second derivative of `f` is complex bilinear
  have hevf : fderiv ℝ f =ᶠ[𝓝 z] fun x => (fderiv ℂ f x).restrictScalars ℝ := by
    filter_upwards [hV.mem_nhds hz] with x hx
    exact ((hfC x hx).hasFDerivAt.restrictScalars ℝ).fderiv
  have hC : DifferentiableAt ℂ (fderiv ℂ f) z :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hf'' := (((restrictScalarsL ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) ℝ
    ℝ).hasFDerivAt.comp z
    (hC.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq hevf).fderiv
  set B := fderiv ℂ (fderiv ℂ f) z
  have hB : ∀ a b, fderiv ℝ (fderiv ℝ f) z a b = B a b := fun a b => by
    rw [hf'']
    rfl
  have hDR : fderiv ℝ f z = D'.restrictScalars ℝ := (hD.restrictScalars ℝ).fderiv
  set Q := fderiv ℝ (fderiv ℝ r) w
  set L := fderiv ℝ r w
  have hRH : ∀ a b, realHessian (r ∘ f) z a b = L (B a b) + Q (D' a) (D' b) := fun a b => by
    simp only [realHessian, hH, add_apply, coe_comp, Function.comp_apply, compL_apply,
      flip_apply, hB, hDR, coe_restrictScalars']
  -- the entries of the complex Hessian of `r ∘ f`
  have hentry : ∀ j k, complexHessian (r ∘ f) z j k =
      hermForm Q (D' (EuclideanSpace.single j 1)) (D' (EuclideanSpace.single k 1)) := by
    intro j k
    rw [complexHessian_apply]
    simp only [hRH, map_smul, hermForm]
    have h1 : L (I • I • B (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) =
        -L (B (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) := by
      rw [smul_smul, I_mul_I, neg_one_smul, map_neg]
    simp only [smul_apply, h1]
    push_cast
    ring
  have hentry_r : ∀ l m, complexHessian r w l m =
      hermForm Q (EuclideanSpace.single l 1) (EuclideanSpace.single m 1) := fun l m => rfl
  -- expand in the standard basis
  ext j k
  rw [transpose_apply, hentry k j, Matrix.mul_apply]
  have hsum : hermForm Q (D' (EuclideanSpace.single k 1)) (D' (EuclideanSpace.single j 1)) =
      ∑ l, ∑ m, D l k * (starRingEnd ℂ) (D m j) * complexHessian r w l m := by
    change hermFormₛₗ Q (D' (EuclideanSpace.single k 1)) (D' (EuclideanSpace.single j 1)) = _
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr (D' (EuclideanSpace.single k 1)),
      ← (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr (D' (EuclideanSpace.single j 1))]
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    simp only [map_sum, map_smul, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum, hentry_r]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [D, hermFormₛₗ, LinearMap.mk₂'ₛₗ_apply]
    ring
  rw [hsum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [conjTranspose_apply, transpose_apply, RCLike.star_def]
  ring

end MetaMathlibExt
