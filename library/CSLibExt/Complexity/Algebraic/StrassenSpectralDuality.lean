/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.StrassenAsymptoticSpectrum
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Matrix multiplication finite tensors and quantum functionals

The matrix multiplication tensor `⟨m, n, p⟩` as a finite tensor, the entanglement polytope of a
complex finite tensor, and the quantum functionals `F^θ` of Christandl, Vrana and Zuiddam, which
take the value `2^E` at a nonzero tensor, for the supremum `E` of the weighted sums of base-2
Shannon entropies of the three spectra in the entanglement polytope, and `0` at the zero tensor.
-/

set_option autoImplicit false

open scoped NNReal TensorProduct
open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

public section

namespace Cslib.Complexity.Algebraic.AsymptoticSpectrum

universe u

/-- **Matrix multiplication finite tensor.** For a field `K` and natural numbers `m`, `n`, `p`,
the finite tensor `⟨m, n, p⟩` of dimensions `m * n`, `n * p` and `p * m` whose coefficient array
is the matrix multiplication tensor `matrixMultiplicationTensor K m n p`, with the matrix
coordinates of each factor numbered by `finProdFinEquiv`.

Source: M. Christandl, P. Vrana and J. Zuiddam, *Barriers for fast matrix multiplication from
irreversibility*, Theory of Computing 17 (2021), article 2, pp. 1–32 (not read; unverified); read
in arXiv:1812.06952v4, whose numbering is used: equation (6) (§2.1, p. 6). -/
noncomputable def matrixMultiplicationFiniteTensor (K : Type u) [Field K] (m n p : ℕ) :
    FiniteTensor K :=
  ⟨m * n, n * p, p * m, (trilinearTensorCoefficients K _ _ _).symm fun a b c ↦
    matrixMultiplicationTensor K m n p (finProdFinEquiv.symm a) (finProdFinEquiv.symm b)
      (finProdFinEquiv.symm c)⟩

/-- **Unfolding the matrix multiplication finite tensor.**
`matrixMultiplicationFiniteTensor K m n p` is the finite tensor of dimensions `m * n`, `n * p`
and `p * m` whose coefficient array takes the value
`matrixMultiplicationTensor K m n p (i, j) (j', k) (k', i')` at the coordinates numbered
`finProdFinEquiv (i, j)`, `finProdFinEquiv (j', k)` and `finProdFinEquiv (k', i')`. -/
theorem matrixMultiplicationFiniteTensor_def (K : Type u) [Field K] (m n p : ℕ) :
    matrixMultiplicationFiniteTensor K m n p =
      ⟨m * n, n * p, p * m, (trilinearTensorCoefficients K _ _ _).symm fun a b c ↦
        matrixMultiplicationTensor K m n p (finProdFinEquiv.symm a) (finProdFinEquiv.symm b)
          (finProdFinEquiv.symm c)⟩ := by
  unfold matrixMultiplicationFiniteTensor
  rfl

/-- **Entanglement polytope.** For a complex finite tensor `T` with dimensions `a`, `b` and `c`,
the set of the triples `(r₁(ψ), r₂(ψ), r₃(ψ))` over the arrays `ψ : Fin a → Fin b → Fin c → ℂ`
with `∑ |ψ i j k|² = 1` in the closure of the orbit of the coefficient array of `T` under the
maps `A ⊗ B ⊗ C` of linear automorphisms `A`, `B`, `C` of the three coordinate spaces. Here
`r_l(ψ)` is the nonincreasingly ordered tuple of the eigenvalues of the `l`th marginal
`M_l M_lᴴ` of `ψ`, where `M_l` is the flattening of `ψ` whose rows are indexed by the `l`th
coordinate.

Source: M. Christandl, P. Vrana and J. Zuiddam, *Universal points in the asymptotic spectrum of
tensors*, J. Amer. Math. Soc. 36 (2023), no. 1, pp. 31–79 (not read; unverified); read in
arXiv:1709.07851v3, whose numbering is used: the marginals (§3.2, p. 23) and the entanglement
polytope (§3.4, p. 27). -/
def entanglementPolytope (T : FiniteTensor ℂ) :
    Set ((Fin (Fintype.card (Fin T.leftDim)) → ℝ) × (Fin (Fintype.card (Fin T.middleDim)) → ℝ) ×
      (Fin (Fintype.card (Fin T.rightDim)) → ℝ)) :=
  {r | ∃ ψ ∈ closure {φ : Fin T.leftDim → Fin T.middleDim → Fin T.rightDim → ℂ |
      ∃ (A : (Fin T.leftDim → ℂ) ≃ₗ[ℂ] (Fin T.leftDim → ℂ))
        (B : (Fin T.middleDim → ℂ) ≃ₗ[ℂ] (Fin T.middleDim → ℂ))
        (C : (Fin T.rightDim → ℂ) ≃ₗ[ℂ] (Fin T.rightDim → ℂ)),
        trilinearTensorCoefficients ℂ _ _ _
          (TensorProduct.map (TensorProduct.map A.toLinearMap B.toLinearMap) C.toLinearMap
            T.value) = φ},
      ∑ i, ∑ j, ∑ k, ‖ψ i j k‖ ^ 2 = 1 ∧
      r = ((Matrix.isHermitian_mul_conjTranspose_self
              (Matrix.of fun i (jk : Fin T.middleDim × Fin T.rightDim) ↦
                ψ i jk.1 jk.2)).eigenvalues₀,
            (Matrix.isHermitian_mul_conjTranspose_self
              (Matrix.of fun j (ik : Fin T.leftDim × Fin T.rightDim) ↦
                ψ ik.1 j ik.2)).eigenvalues₀,
            (Matrix.isHermitian_mul_conjTranspose_self
              (Matrix.of fun k (ij : Fin T.leftDim × Fin T.middleDim) ↦
                ψ ij.1 ij.2 k)).eigenvalues₀)}

/-- **Membership in the entanglement polytope.** A triple `r` lies in the entanglement polytope
of `T` exactly when `r` is the triple of the nonincreasingly ordered eigenvalue tuples of the
three marginals `M_l M_lᴴ` of some array `ψ` with `∑ |ψ i j k|² = 1` in the closure of the orbit
of the coefficient array of `T` under the maps `A ⊗ B ⊗ C` of linear automorphisms. -/
theorem mem_entanglementPolytope_iff (T : FiniteTensor ℂ)
    (r : (Fin (Fintype.card (Fin T.leftDim)) → ℝ) × (Fin (Fintype.card (Fin T.middleDim)) → ℝ) ×
      (Fin (Fintype.card (Fin T.rightDim)) → ℝ)) :
    r ∈ entanglementPolytope T ↔
      ∃ ψ ∈ closure {φ : Fin T.leftDim → Fin T.middleDim → Fin T.rightDim → ℂ |
        ∃ (A : (Fin T.leftDim → ℂ) ≃ₗ[ℂ] (Fin T.leftDim → ℂ))
          (B : (Fin T.middleDim → ℂ) ≃ₗ[ℂ] (Fin T.middleDim → ℂ))
          (C : (Fin T.rightDim → ℂ) ≃ₗ[ℂ] (Fin T.rightDim → ℂ)),
          trilinearTensorCoefficients ℂ _ _ _
            (TensorProduct.map (TensorProduct.map A.toLinearMap B.toLinearMap) C.toLinearMap
              T.value) = φ},
        ∑ i, ∑ j, ∑ k, ‖ψ i j k‖ ^ 2 = 1 ∧
        r = ((Matrix.isHermitian_mul_conjTranspose_self
                (Matrix.of fun i (jk : Fin T.middleDim × Fin T.rightDim) ↦
                  ψ i jk.1 jk.2)).eigenvalues₀,
              (Matrix.isHermitian_mul_conjTranspose_self
                (Matrix.of fun j (ik : Fin T.leftDim × Fin T.rightDim) ↦
                  ψ ik.1 j ik.2)).eigenvalues₀,
              (Matrix.isHermitian_mul_conjTranspose_self
                (Matrix.of fun k (ij : Fin T.leftDim × Fin T.middleDim) ↦
                  ψ ij.1 ij.2 k)).eigenvalues₀) := by
  unfold entanglementPolytope
  exact Iff.rfl

open scoped Classical in
/-- **Quantum functional.** For weights `θ : Fin 3 → ℝ` and a complex finite tensor `T`, the
value `F^θ(T) = 2^E`, where `E` is the supremum of `θ 0 * H μ₁ + θ 1 * H μ₂ + θ 2 * H μ₃` over
the triples `(μ₁, μ₂, μ₃)` of the entanglement polytope of `T` and
`H μ = ∑ i, Real.negMulLog (μ i) / Real.log 2` is the base-2 Shannon entropy; `F^θ(T) = 0`
when `T` is zero. The quantum functionals of Christandl, Vrana and Zuiddam are the case of
probability vectors `θ`, with nonnegative weights of sum `1`.

Source: M. Christandl, P. Vrana and J. Zuiddam, *Universal points in the asymptotic spectrum of
tensors*, J. Amer. Math. Soc. 36 (2023), no. 1, pp. 31–79 (not read; unverified); read in
arXiv:1709.07851v3, whose numbering is used: the Shannon entropy (§2, p. 10), the value `0` at
the zero tensor (Definition 3.16, p. 23) and equation (25) (§3.4, p. 27). -/
noncomputable def quantumFunctional (θ : Fin 3 → ℝ) (T : FiniteTensor ℂ) : ℝ≥0 :=
  if T.value = 0 then 0 else
    (2 : ℝ≥0) ^ sSup ((fun μ ↦ θ 0 * ((∑ i, Real.negMulLog (μ.1 i)) / Real.log 2) +
      θ 1 * ((∑ i, Real.negMulLog (μ.2.1 i)) / Real.log 2) +
      θ 2 * ((∑ i, Real.negMulLog (μ.2.2 i)) / Real.log 2)) '' entanglementPolytope T)

open scoped Classical in
/-- **Unfolding the quantum functional.** `quantumFunctional θ T` is `0` when `T` is zero and
otherwise `2` raised to the supremum of `θ 0 * H μ₁ + θ 1 * H μ₂ + θ 2 * H μ₃` over the triples
`(μ₁, μ₂, μ₃)` of the entanglement polytope of `T`, where
`H μ = ∑ i, Real.negMulLog (μ i) / Real.log 2`. -/
theorem quantumFunctional_def (θ : Fin 3 → ℝ) (T : FiniteTensor ℂ) :
    quantumFunctional θ T = if T.value = 0 then 0 else
      (2 : ℝ≥0) ^ sSup ((fun μ ↦ θ 0 * ((∑ i, Real.negMulLog (μ.1 i)) / Real.log 2) +
        θ 1 * ((∑ i, Real.negMulLog (μ.2.1 i)) / Real.log 2) +
        θ 2 * ((∑ i, Real.negMulLog (μ.2.2 i)) / Real.log 2)) '' entanglementPolytope T) := by
  unfold quantumFunctional
  rfl

end Cslib.Complexity.Algebraic.AsymptoticSpectrum
