/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.CauchyKovalevskaya
public import MathlibExt.Analysis.HausdorffMoments
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Basic

/-!
# Noncharacteristic hypersurface for a linear system
-/

@[expose] public section

namespace WantedExt.Analysis.NoncharacteristicHypersurfaceWanted

open scoped BigOperators InnerProductSpace
open MathlibExt.Analysis.CauchyKovalevskayaWanted.Analysis (E)
open MathlibExt.Analysis.HausdorffMomentsWanted.Analysis (monomial)

noncomputable def principalSymbol {d s : ℕ} (m : ℕ)
    (A : (Fin d → ℕ) → E d → Matrix (Fin s) (Fin s) ℂ)
    (x₀ ξ : E d) : Matrix (Fin s) (Fin s) ℂ :=
  ∑ α ∈ (Finset.Iic fun _ => m).filter (fun α => ∑ i, α i = m),
    (monomial α ξ : ℂ) • A α x₀

/-- **Noncharacteristic hypersurface for a linear system.** For natural numbers
`d`, `s`, and `m`, let `A_α(x) : Matrix (Fin s) (Fin s) ℂ` be the square matrix
coefficients of `P(x, ∂) = ∑_{|α| ≤ m} A_α(x) (-i∂)^α` on real Euclidean
`d`-space. Its principal symbol is
`Λ(x₀, ξ) = ∑_{|α| = m} A_α(x₀) ξ^α` (`principalSymbol`), where
`ξ^α = ∏_j ξ_j^{α_j}` (`monomial`). The noncharacteristic predicate `Q` is
defined by `Q ↔ (φ x₀ = 0 ∧ ContDiff ℝ m φ ∧ ∃ φ' ν, HasFDerivAt φ φ' x₀ ∧
φ' ≠ 0 ∧ (∀ v, φ' v = ⟪ν, v⟫_ℝ) ∧ det Λ(x₀, ν) ≠ 0)`.
Here `φ'` is the Fréchet derivative and `ν` is its conormal vector under the
Euclidean inner product. Thus the regular hypersurface `φ = 0` is
noncharacteristic at `x₀` exactly when `det Λ(x₀, Dφ(x₀)) ≠ 0`.
Only coefficients of total order `m` enter the test.

Source: Xinwei Yu, *The Cauchy-Kowalevski Theorem*, University of Alberta Math 527,
lecture dated 8 September 2008, §3, regular hypersurface (27)–(28), Example 6 and (31),
PDF p. 4; Definition 7 and (35)–(38), PDF p. 5
(https://www.math.ualberta.ca/~xinweiyu/527.1.08f/lec02.pdf#page=5). -/
public def_wanted noncharacteristicHypersurface (d s m : ℕ)
    (A : (Fin d → ℕ) → E d → Matrix (Fin s) (Fin s) ℂ)
    (φ : E d → ℝ) (x₀ : E d) :
    { Q : Prop //
      Q ↔ (φ x₀ = 0 ∧ ContDiff ℝ (m : ℕ∞) φ ∧
        ∃ (φ' : E d →L[ℝ] ℝ) (ν : E d),
          HasFDerivAt φ φ' x₀ ∧ φ' ≠ 0 ∧
          (∀ v, φ' v = ⟪ν, v⟫_ℝ) ∧
          (principalSymbol m A x₀ ν).det ≠ 0) }

end WantedExt.Analysis.NoncharacteristicHypersurfaceWanted
