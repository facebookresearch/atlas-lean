/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.QuantumInformation.StateDependentNorm

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder NNReal

universe u v w x y

namespace MathlibExt.QuantumInformation.StateDependentNormWanted

/-- **States, state-dependent seminorm and approximation.** A normalized positive
complex-linear functional on a unital star-ordered algebra defines the GNS seminorm,
with Cauchy–Schwarz, left contraction, additive approximation errors and monotone
unital star-algebra pullback. Unit-vector and density-matrix functionals are states.
The pre-GNS pairing is algebraic; only the unit-vector realization uses a
C*-algebra. The existential decomposition supplies Mathlib's pre-GNS instance without
an additional hypothesis on the algebra.

Finite-family refinement: questions and outcomes have finite types, questions carry
probability weights, outcomes are summed, and the error bound is exactly `δ²`.
Individual tolerances are real; the squared criterion retains `0 ≤ δ`.
Family tolerances are nonnegative. No faithfulness or measurement assumptions are made.

Sources: Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP\* = RE*,
[arXiv:2001.04383](https://arxiv.org/abs/2001.04383), §5.2; M. de la Salle,
*Orthogonalization of positive operator valued measures*, Comptes Rendus.
Mathématique 360 (2022), 549–560, pp. 551–552. -/
public theorem_wanted states_stateDependentNorm_approximation
    {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (hφ : φ 1 = 1) :
    (∀ a : A, φ.stateSeminorm a = Real.sqrt (φ (star a * a)).re) ∧
    (∃ h : SelfAdjointDecompose A, letI := h;
      (∀ a b : A, ⟪φ.toPreGNS a, φ.toPreGNS b⟫_ℂ = φ (star a * b)) ∧
      (∀ a : A, φ.stateSeminorm a = ‖φ.toPreGNS a‖)) ∧
    (∀ a b : A, ‖φ (star a * b)‖ ≤ φ.stateSeminorm a * φ.stateSeminorm b) ∧
    (∀ a c : A, star c * c ≤ 1 → φ.stateSeminorm (c * a) ≤ φ.stateSeminorm a) ∧
    (∀ (δ : ℝ) (a b : A), φ.StateClose δ a b ↔ φ.stateSeminorm (a - b) ≤ δ) ∧
    (∀ (δ : ℝ) (a b : A), φ.StateClose δ a b ↔
      0 ≤ δ ∧ (φ (star (a - b) * (a - b))).re ≤ δ ^ 2) ∧
    (∀ (δ ε : ℝ) (a b c : A), φ.StateClose δ a b → φ.StateClose ε b c →
      φ.StateClose (δ + ε) a c) ∧
    (∀ (Q : Type v) (O : Type w) [Fintype Q] [Fintype O]
        (μ : PMF Q) (δ : ℝ≥0) (F G : Q → O → A),
      φ.StateFamilyClose μ δ F G ↔
        ∑ q, (μ q).toReal * ∑ o, φ.stateSeminorm (F q o - G q o) ^ 2 ≤
          (δ : ℝ) ^ 2) ∧
    (∀ (Q : Type v) (O : Type w) [Fintype Q] [Fintype O]
        (μ : PMF Q) (δ : ℝ≥0) (F G : Q → O → A),
      φ.StateFamilyClose μ δ F G ↔
        ∑ q, (μ q).toReal * ∑ o, (φ (star (F q o - G q o) * (F q o - G q o))).re ≤
          (δ : ℝ) ^ 2) ∧
    (∀ (B : Type x) [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
        [PartialOrder B] [StarOrderedRing B] (f : B →⋆ₐ[ℂ] A), Monotone f →
      ∃ ψ : B →ₚ[ℂ] ℂ, (∀ b : B, ψ b = φ (f b)) ∧ ψ 1 = 1 ∧
        ∀ b : B, ψ.stateSeminorm b = φ.stateSeminorm (f b)) ∧
    (∀ (C : Type x) [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
        (σ : C →ₚ[ℂ] ℂ), σ 1 = 1 →
      ∃ ξ : σ.GNS, ‖ξ‖ = 1 ∧
        ∀ a : C, σ.stateSeminorm a = ‖σ.gnsStarAlgHom a ξ‖) ∧
    (∀ (n : Type y) [Fintype n] [DecidableEq n] (v : n → ℂ),
      dotProduct (star v) v = 1 → ∃ σ : Matrix n n ℂ →ₚ[ℂ] ℂ,
        σ 1 = 1 ∧ ∀ M : Matrix n n ℂ, σ M = dotProduct (star v) (M.mulVec v)) ∧
    (∀ (n : Type y) [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ),
      ρ.PosSemidef → ρ.trace = 1 → ∃ σ : Matrix n n ℂ →ₚ[ℂ] ℂ,
        σ 1 = 1 ∧ ∀ M : Matrix n n ℂ, σ M = (ρ * M).trace)

end MathlibExt.QuantumInformation.StateDependentNormWanted
