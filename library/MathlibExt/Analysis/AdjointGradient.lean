/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.Jacobian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Adjoint gradients

## Main results

* `MetaMathlibExt.adjoint_gradient_eq` proves the adjoint gradient formula for a supplied
  state, differentiable at the base parameter, satisfying a residual equation on open domains,
  with a supplied adjoint; no invertibility of the state Jacobian is assumed. It also proves the
  parameter-dependent linear specialization, holding the state fixed in the parameter derivative
  of the matrix; differentiability of the matrix and right-hand side follows from that of the
  residual.
* The private lemma `MetaMathlibExt.jacobian_graph_mulVec` splits the derivative along a state
  graph into state and parameter contributions when both functions are differentiable at the
  base points.

The proof differentiates the state equation and the objective along the state graph, pairs the
differentiated state equation with the adjoint (so the state derivative never has to be solved
for), and uses local equality of the linear residual on the open state–parameter domain.

Source: S. G. Johnson, *Notes on adjoint methods for 18.335*, updated April 30, 2021,
§2 (linear equations) and §3 (nonlinear equations), equations (1)–(3):
https://math.mit.edu/~stevenj/18.336/adjoint.pdf. The setting there, with an invertible state
Jacobian and continuously differentiable data, is a special case.
-/

public section

namespace MetaMathlibExt

open scoped Matrix.Norms.Elementwise

private theorem jacobian_graph_mulVec {M P N : ℕ}
    (f : ((Fin M → ℝ) × (Fin P → ℝ)) → (Fin N → ℝ))
    (x : (Fin P → ℝ) → (Fin M → ℝ)) (p : Fin P → ℝ)
    (hf : DifferentiableAt ℝ f (x p, p)) (hx : DifferentiableAt ℝ x p)
    (v : Fin P → ℝ) :
    (jacobianMatrix (fun q => f (x q, q)) p).mulVec v =
      (jacobianMatrix (fun y => f (y, p)) (x p)).mulVec (fderiv ℝ x p v) +
        (jacobianMatrix (fun q => f (x p, q)) p).mulVec v := by
  have hl := hf.hasFDerivAt.comp (f := fun y => (y, p)) (x p) (hasFDerivAt_prodMk_left (x p) p)
  have hr := hf.hasFDerivAt.comp (f := fun q => (x p, q)) p (hasFDerivAt_prodMk_right (x p) p)
  have hc := hf.hasFDerivAt.comp (f := fun q => (x q, q)) p
    (hx.hasFDerivAt.prodMk (hasFDerivAt_id p))
  simp only [Function.comp_def] at hl hr hc
  rw [jacobianMatrix_mulVec_eq_fderiv _ _ hc.differentiableAt,
    jacobianMatrix_mulVec_eq_fderiv _ _ hl.differentiableAt,
    jacobianMatrix_mulVec_eq_fderiv _ _ hr.differentiableAt,
    hc.fderiv, hl.fderiv, hr.fderiv]
  simpa using (fderiv ℝ f (x p, p)).map_add (fderiv ℝ x p v, 0) (0, v)

/-- **Adjoint formula for an implicitly defined output.** Let `U` and `W` be open parameter
and state–parameter domains, and let `f` be differentiable on `W`. Suppose `(x q, q) ∈ W` and
`f (x q, q) = 0` for every `q ∈ U`. At `p ∈ U`, if `g` is differentiable at `(x p, p)`, `x` is
differentiable at `p`, and `lam` satisfies `f_x.transpose.mulVec lam = g_x`, then the row
gradient of `G q = g (x q, q)` is `g_p - Matrix.vecMul lam f_p`. The state Jacobian `f_x` need
not be invertible. Scalar outputs are represented by the sole row of a Jacobian with output
space `Fin 1 → ℝ`.

For `A` and `b` with `f (y, q) = (A q).mulVec y - b q` on `W`, the adjoint equation reads
`(A p).transpose.mulVec lam = g_x` and the gradient is
`g_p - Matrix.vecMul lam (A_p x - b_p)`. Column `i` of `A_p x` is
`(deriv (fun t : ℝ => A (p + t • Pi.single i 1)) 0).mulVec (x p)`; the state is held fixed
in this parameter derivative. No regularity of `A` or `b` is assumed: near `p`, each column of
`A` is a difference quotient of `f` in the state variable, so `A` and `b` are differentiable at
`p` because `f` is differentiable on the open set `W`. The proof uses that the state Jacobian is
`A p`.

Source: S. G. Johnson, *Notes on adjoint methods for 18.335*, updated April 30, 2021,
§2 (linear equations) and §3 (nonlinear equations), equations (1)–(3):
https://math.mit.edu/~stevenj/18.336/adjoint.pdf. The setting there, with `f`, `g`, `x`, `A`
and `b` continuously differentiable and an invertible state Jacobian, is a special case. -/
public theorem adjoint_gradient_eq
    {M P : ℕ}
    (U : Set (Fin P → ℝ)) (W : Set ((Fin M → ℝ) × (Fin P → ℝ)))
    (f : ((Fin M → ℝ) × (Fin P → ℝ)) → (Fin M → ℝ))
    (g : ((Fin M → ℝ) × (Fin P → ℝ)) → ℝ)
    (x : (Fin P → ℝ) → (Fin M → ℝ))
    (hU : IsOpen U) (hW : IsOpen W)
    (hf : DifferentiableOn ℝ f W)
    (hgraph : ∀ q ∈ U, (x q, q) ∈ W)
    (hstate : ∀ q ∈ U, f (x q, q) = 0)
    (p : Fin P → ℝ) (hp : p ∈ U)
    (hg : DifferentiableAt ℝ g (x p, p)) (hx : DifferentiableAt ℝ x p)
    (lam : Fin M → ℝ)
    (hadjoint : (jacobianMatrix (fun y => f (y, p)) (x p)).transpose.mulVec lam =
      jacobianMatrix (fun y => fun _ : Fin 1 => g (y, p)) (x p) 0) :
    (jacobianMatrix (fun q => fun _ : Fin 1 => g (x q, q)) p 0 =
      jacobianMatrix (fun q => fun _ : Fin 1 => g (x p, q)) p 0 -
        Matrix.vecMul lam (jacobianMatrix (fun q => f (x p, q)) p)) ∧
    ∀ (A : (Fin P → ℝ) → Matrix (Fin M) (Fin M) ℝ)
      (b : (Fin P → ℝ) → (Fin M → ℝ))
      (hlinear : ∀ z ∈ W, f z = (A z.2).mulVec z.1 - b z.2),
      (A p).transpose.mulVec lam =
          jacobianMatrix (fun y => fun _ : Fin 1 => g (y, p)) (x p) 0 ∧
        jacobianMatrix (fun q => fun _ : Fin 1 => g (x q, q)) p 0 =
          jacobianMatrix (fun q => fun _ : Fin 1 => g (x p, q)) p 0 -
            Matrix.vecMul lam (fun j i =>
              (deriv (fun t : ℝ => A (p + t • Pi.single i 1)) 0).mulVec (x p) j -
                jacobianMatrix b p j i)
    := by
  have hdf := hf.differentiableAt (hW.mem_nhds (hgraph p hp))
  have hdg := hg
  have hdx := hx
  have hdgv : DifferentiableAt ℝ (fun z => fun _ : Fin 1 => g z) (x p, p) :=
    differentiableAt_pi.mpr (fun _ => hdg)
  have hzero : (fun q => f (x q, q)) =ᶠ[nhds p] (fun _ => 0) :=
    Filter.eventually_of_mem (hU.mem_nhds hp) hstate
  have hderivzero : fderiv ℝ (fun q => f (x q, q)) p = 0 := by
    rw [hzero.fderiv_eq, fderiv_const_apply]
  have hfirst : jacobianMatrix (fun q => fun _ : Fin 1 => g (x q, q)) p 0 =
      jacobianMatrix (fun q => fun _ : Fin 1 => g (x p, q)) p 0 -
        Matrix.vecMul lam (jacobianMatrix (fun q => f (x p, q)) p) := by
    ext i
    let v : Fin P → ℝ := Pi.single i 1
    have hs := jacobian_graph_mulVec f x p hdf hdx v
    rw [jacobianMatrix_mulVec_eq_fderiv _ _
      (by simpa only [Function.comp_def] using
        hdf.comp (f := fun q => (x q, q)) p (hdx.prodMk differentiableAt_id)) v, hderivzero] at hs
    have ho := congrFun (jacobian_graph_mulVec (fun z => fun _ : Fin 1 => g z)
      x p hdgv hdx v) 0
    have ha := congrArg (fun w => lam ⬝ᵥ w) hs
    rw [dotProduct_add, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hadjoint] at ha
    simp only [zero_apply, dotProduct_zero] at ha
    rw [Matrix.dotProduct_mulVec lam] at ha
    simp only [v, Matrix.mulVec_single_one, Pi.add_apply, Matrix.col_apply] at ho
    simp only [Pi.sub_apply]
    have he : (jacobianMatrix (fun y => fun _ : Fin 1 => g (y, p)) (x p)).mulVec
        (fderiv ℝ x p v) 0 =
        jacobianMatrix (fun y => fun _ : Fin 1 => g (y, p)) (x p) 0 ⬝ᵥ fderiv ℝ x p v := rfl
    simp only [v] at he
    rw [he] at ho
    simp only [v, dotProduct_single, mul_one] at ha
    linarith
  refine ⟨hfirst, fun A b hlinear => ?_⟩
  have hxpW := hgraph p hp
  have hev : ∀ k : Fin M, ∃ s : ℝ, s ≠ 0 ∧ (x p + s • Pi.single k (1 : ℝ), p) ∈ W := by
    intro k
    have hc : Continuous fun s : ℝ => (x p + s • Pi.single k (1 : ℝ), p) := by fun_prop
    have h0 : (fun s : ℝ => (x p + s • Pi.single k (1 : ℝ), p)) 0 ∈ W := by simpa using hxpW
    have hmem : ∀ᶠ s in nhdsWithin (0 : ℝ) {0}ᶜ, (x p + s • Pi.single k (1 : ℝ), p) ∈ W :=
      nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (hW.mem_nhds h0))
    obtain ⟨s, hs1, hs2⟩ := (hmem.and self_mem_nhdsWithin).exists
    exact ⟨s, hs2, hs1⟩
  choose s hs0 hsW using hev
  have hnear : ∀ᶠ q in nhds p, (x p, q) ∈ W ∧
      ∀ k, (x p + s k • Pi.single k (1 : ℝ), q) ∈ W := by
    refine Filter.Eventually.and ?_ (Filter.eventually_all.mpr fun k => ?_)
    · exact (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hW.mem_nhds hxpW)
    · exact (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hW.mem_nhds (hsW k))
  have hAeq : A =ᶠ[nhds p] fun q => fun i k =>
      (s k)⁻¹ * (f (x p + s k • Pi.single k (1 : ℝ), q) i - f (x p, q) i) := by
    filter_upwards [hnear] with q hq
    ext i k
    have h1 := hlinear (x p + s k • Pi.single k (1 : ℝ), q) (hq.2 k)
    have h2 := hlinear (x p, q) hq.1
    simp only at h1 h2
    rw [h1, h2]
    have hcol : (A q).mulVec (x p + s k • Pi.single k (1 : ℝ)) i =
        (A q).mulVec (x p) i + s k * A q i k := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.sub_apply, hcol]
    field_simp [hs0 k]
    ring
  have hdA : DifferentiableAt ℝ A p := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hAeq
    refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun k => ?_
    have hdk := hf.differentiableAt (hW.mem_nhds (hsW k))
    have h1 : DifferentiableAt ℝ (fun q => f (x p + s k • Pi.single k (1 : ℝ), q)) p :=
      hdk.comp p ((differentiableAt_const _).prodMk differentiableAt_id)
    have h2 : DifferentiableAt ℝ (fun q => f (x p, q)) p :=
      hdf.comp p ((differentiableAt_const _).prodMk differentiableAt_id)
    exact ((differentiableAt_pi.mp h1 i).sub (differentiableAt_pi.mp h2 i)).const_mul _
  let K : Matrix (Fin M) (Fin M) ℝ →L[ℝ] (Fin M → ℝ) :=
    LinearMap.toContinuousLinearMap ((Matrix.mulVecBilin ℝ ℝ).flip (x p))
  have hdb : DifferentiableAt ℝ b p := by
    have hbeq : b =ᶠ[nhds p] fun q => K (A q) - f (x p, q) := by
      filter_upwards [hnear] with q hq
      have h2 : f (x p, q) = K (A q) - b q := hlinear (x p, q) hq.1
      rw [h2, sub_sub_cancel]
    have h2 : DifferentiableAt ℝ (fun q => f (x p, q)) p :=
      hdf.comp p ((differentiableAt_const _).prodMk differentiableAt_id)
    exact ((K.differentiableAt.comp p hdA).sub h2).congr_of_eventuallyEq hbeq
  let L : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (A p))
  have heqx : (fun y => f (y, p)) =ᶠ[nhds (x p)]
      (fun y => L y - b p) := by
    have hn := (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hW.mem_nhds (hgraph p hp))
    filter_upwards [hn] with y hy
    exact hlinear (y, p) hy
  have hl : HasFDerivAt (fun y => f (y, p)) L (x p) :=
    (L.hasFDerivAt.sub_const (b p)).congr_of_eventuallyEq heqx
  have hmatrix : jacobianMatrix (fun y => f (y, p)) (x p) = A p := by
    calc
      _ = jacobianMatrix (fun y => (A p).mulVec y) (x p) := by
        rw [jacobianMatrix_eq_toMatrix'_fderiv _ _ hl.differentiableAt,
          jacobianMatrix_eq_toMatrix'_fderiv (fun y => (A p).mulVec y) (x p)
            L.differentiableAt, hl.fderiv]
        change LinearMap.toMatrix' L.toLinearMap =
          LinearMap.toMatrix' (fderiv ℝ L (x p)).toLinearMap
        rw [L.fderiv]
      _ = A p := jacobianMatrix_fun_mulVec (A p) (x p)
  refine ⟨by simpa only [hmatrix] using hadjoint, ?_⟩
  have heqp : (fun q => f (x p, q)) =ᶠ[nhds p]
      (fun q => K (A q) - b q) := by
    have hn := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hW.mem_nhds (hgraph p hp))
    filter_upwards [hn] with q hq
    exact hlinear (x p, q) hq
  have hk : HasFDerivAt (fun q => f (x p, q))
      (K.comp (fderiv ℝ A p) - fderiv ℝ b p) p :=
    ((K.hasFDerivAt.comp p hdA.hasFDerivAt).sub hdb.hasFDerivAt).congr_of_eventuallyEq heqp
  have hparameter : jacobianMatrix (fun q => f (x p, q)) p =
      (fun j i => (deriv (fun t : ℝ => A (p + t • Pi.single i 1)) 0).mulVec (x p) j -
        jacobianMatrix b p j i) := by
    ext j i
    have hline : HasDerivAt (fun t : ℝ => p + t • Pi.single i (1 : ℝ))
        (Pi.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add p
    have hAi := hdA.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    simp only [Function.comp_def] at hAi
    calc
      _ = (fderiv ℝ A p (Pi.single i 1)).mulVec (x p) j -
          fderiv ℝ b p (Pi.single i 1) j := by
        rw [jacobianMatrix_apply_of_differentiableAt _ _ hk.differentiableAt, hk.fderiv]
        rfl
      _ = _ := by
        rw [jacobianMatrix_apply_of_differentiableAt b p hdb]
        exact congrArg (fun C : Matrix (Fin M) (Fin M) ℝ =>
          C.mulVec (x p) j - fderiv ℝ b p (Pi.single i 1) j) hAi.deriv.symm
  simpa only [hparameter] using hfirst

end MetaMathlibExt
