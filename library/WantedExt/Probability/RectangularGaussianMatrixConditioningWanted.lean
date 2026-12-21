/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Conditioning a Gaussian matrix on its action from both sides

We specify a single regular conditional law on all compatible observation pairs,
not the value of an arbitrary version at a possibly null observation.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal ProbabilityTheory

namespace ProbabilityTheory

/-- Let `μ` be the law of an `n × N` matrix `A` of independent centered real Gaussian
entries of variance `1/n`. For fixed full-column-rank matrices `Q` and `M` with `r` and
`s` columns respectively, there is a Markov kernel disintegrating the joint law of
`(A Q, Aᵀ M)` and `A` over the observation law. At every `(Y, X)` with `Mᵀ Y = Xᵀ Q`,
its law is obtained from a fresh independent draw `B` from `μ` by adding
`(I - P_M) B (I - P_Q)` to `Y Q⁺ + M (Mᵀ M)⁻¹ Xᵀ - P_M Y Q⁺`, where
`Q⁺ = (Qᵀ Q)⁻¹ Qᵀ` and the projectors are `P_Q = Q Q⁺` and `P_M = M (Mᵀ M)⁻¹ Mᵀ`.
The shift is the entrywise mean, with integrable entries. The residual map is the
Frobenius orthogonal projection: its output satisfies both homogeneous constraints,
and the discarded part is orthogonal to every matrix satisfying them.

Source: [M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs,
with applications to compressed sensing* (§§3.8–3.8.1, Lemmas 11–12, (3.29)–(3.30),
pp. 18–20)][bayatiMontanari2011v4]. The source does not prove the simultaneous kernel
formulation for arbitrary fixed column counts; Lemma 11 uses the AMP history sizes. -/
theorem_wanted exists_conditionalLaw_rectangularGaussianMatrix
    {n N r s : ℕ} (μ : Measure (Matrix (Fin n) (Fin N) ℝ)) [IsProbabilityMeasure μ]
    (hindep : iIndepFun (fun ij : Fin n × Fin N => fun A : Matrix (Fin n) (Fin N) ℝ =>
      A ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (fun A => A i j) = gaussianReal 0 (1 / (n : ℝ≥0)))
    (Q : Matrix (Fin N) (Fin r) ℝ) (M : Matrix (Fin n) (Fin s) ℝ)
    (hQ : Q.rank = r) (hM : M.rank = s) :
    let observe := fun A : Matrix (Fin n) (Fin N) ℝ => (A * Q, Aᵀ * M)
    let Qplus := (Qᵀ * Q)⁻¹ * Qᵀ
    let L := M * (Mᵀ * M)⁻¹
    let PM := L * Mᵀ
    let PQ := Q * Qplus
    let project := fun B : Matrix (Fin n) (Fin N) ℝ => (1 - PM) * B * (1 - PQ)
    (∀ B : Matrix (Fin n) (Fin N) ℝ,
      project B * Q = (0 : Matrix (Fin n) (Fin r) ℝ) ∧
      (project B)ᵀ * M = (0 : Matrix (Fin N) (Fin s) ℝ) ∧
      ∀ C : Matrix (Fin n) (Fin N) ℝ, C * Q = (0 : Matrix (Fin n) (Fin r) ℝ) →
        Cᵀ * M = (0 : Matrix (Fin N) (Fin s) ℝ) →
        ((B - project B) * Cᵀ).trace = 0) ∧
    ∃ K : Kernel (Matrix (Fin n) (Fin r) ℝ × Matrix (Fin N) (Fin s) ℝ)
        (Matrix (Fin n) (Fin N) ℝ),
      IsMarkovKernel K ∧
      (μ.map observe) ⊗ₘ K = μ.map (fun A => (observe A, A)) ∧
      ∀ (Y : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin N) (Fin s) ℝ), Mᵀ * Y = Xᵀ * Q →
        let E := Y * Qplus + L * Xᵀ - PM * Y * Qplus
        K (Y, X) = μ.map (fun B => E + project B) ∧
        ∀ i j, Integrable (fun A => A i j) (K (Y, X)) ∧
          (∫ A, A i j ∂K (Y, X)) = E i j

end ProbabilityTheory
