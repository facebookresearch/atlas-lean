/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.StormerVerlet
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Symplecticity of the Störmer–Verlet method

The two half kicks and the drift have symplectic derivatives: the off-diagonal blocks
of these shears are scalar multiples of the Hessian and the inverse mass matrix.
-/

public section

open Matrix

namespace MathlibExt.Analysis.Numerical

/-- **Symplecticity of the Störmer–Verlet method.** For a symmetric positive definite mass
matrix `M` and a twice continuously differentiable potential `U`, the step for
$H(p,q) = p^{\mathsf T} M^{-1} p / 2 + U(q)$ has a symplectic Jacobian at every `(p, q)`
for every real step size `h`. The gradient coordinates are the derivatives along the standard
basis vectors. Conjugating `stormerVerletMomentum` by `Prod.swap` puts momentum first.
By `SymplecticGroup.mem_iff'`, the Jacobian `A` satisfies `Aᵀ * J * A = J` for `J` with
upper-right block `1` and lower-left block `-1`, the negative of `Matrix.J`. -/
theorem stormerVerletMomentum_symplectic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.PosDef) (U : (ι → ℝ) → ℝ) (hU : ContDiff ℝ 2 U)
    (h : ℝ) (p q : ι → ℝ) :
    let b := Pi.basisFun ℝ ι
    let gradU := fun x i ↦ fderiv ℝ U x (b i)
    let Φ := Prod.swap ∘ stormerVerletMomentum M gradU h ∘ Prod.swap
    LinearMap.toMatrix (b.prod b) (b.prod b) (fderiv ℝ Φ (p, q)).toLinearMap ∈
      symplecticGroup ι ℝ := by
  intro b gradU Φ
  let P := ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)
  let Q := ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)
  -- Evaluate the differential on the coordinate vectors to obtain the gradient.
  let coords : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] (ι → ℝ) :=
    .pi fun i ↦ ContinuousLinearMap.apply ℝ ℝ (b i)
  let H (x : ι → ℝ) := coords.comp (fderiv ℝ (fderiv ℝ U) x)
  have hgrad (x : ι → ℝ) : HasFDerivAt gradU (H x) x := by
    have hd : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right le_rfl
    exact coords.hasFDerivAt.comp x (hd.differentiable one_ne_zero x).hasFDerivAt
  let kick := fun z : (ι → ℝ) × (ι → ℝ) ↦ (z.1 - (h / 2) • gradU z.2, z.2)
  let K (x : ι → ℝ) := (P - (h / 2) • (H x).comp Q).prod Q
  have hk (z) : HasFDerivAt kick (K z.2) z :=
    (P.hasFDerivAt.sub (((hgrad z.2).comp z Q.hasFDerivAt).const_smul (h / 2))).prodMk
      Q.hasFDerivAt
  -- The drift is linear. The two kick derivatives use the old and new positions.
  let drift := P.prod (Q + h • (M⁻¹.mulVecLin.toContinuousLinearMap.comp P))
  have hΦ : HasFDerivAt Φ ((K (drift (kick (p, q))).2).comp (drift.comp (K q))) (p, q) :=
    (hk _).comp _ (drift.hasFDerivAt.comp _ (hk (p, q)))
  have hK (x) : LinearMap.toMatrix (b.prod b) (b.prod b) (K x).toLinearMap ∈
      symplecticGroup ι ℝ := by
    let S := Matrix.of fun i j ↦ -(h / 2) * H x (b j) i
    have hs : Sᵀ = S := by
      ext i j
      exact congrArg (-(h / 2) * ·) (hU.contDiffAt.isSymmSndFDerivAt (by simp) (b i) (b j))
    have he : LinearMap.toMatrix (b.prod b) (b.prod b) (K x).toLinearMap =
        fromBlocks 1 S 0 1 := by
      ext (i | i) (j | j) <;>
        simp [LinearMap.toMatrix_apply, K, P, Q, S, b, Matrix.one_apply, Pi.single_apply]
    simp [he, SymplecticGroup.fromBlocks_mem_iff, hs]
  have hD : LinearMap.toMatrix (b.prod b) (b.prod b) drift.toLinearMap ∈
      symplecticGroup ι ℝ := by
    have he : LinearMap.toMatrix (b.prod b) (b.prod b) drift.toLinearMap =
        fromBlocks 1 0 (h • M⁻¹) 1 := by
      ext (i | i) (j | j) <;>
        simp [LinearMap.toMatrix_apply, drift, P, Q, b, Matrix.one_apply, Pi.single_apply]
    simp [he, SymplecticGroup.fromBlocks_mem_iff, hM.inv.isHermitian.isSymm.eq]
  rw [hΦ.fderiv, ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix_comp _ (b.prod b),
    ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix_comp _ (b.prod b)]
  exact mul_mem (hK _) (mul_mem hD (hK _))

end MathlibExt.Analysis.Numerical
