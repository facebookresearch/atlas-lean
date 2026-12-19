/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.LiminfLimsup

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace WantedExt.QuantumInformation.QuantumChernoffLowerBoundWanted

/-- **Quantum Chernoff lower bound for symmetric hypothesis testing.** Let `ρ₀` and `ρ₁` be
positive-semidefinite, trace-one complex matrices on a finite nonempty orthonormal basis `d`.
For every sequence of Hermitian idempotent test matrices `T n` on the tensor basis `Fin n → d`,
let `(ρ^{⊗n}) i j = ∏ k : Fin n, ρ (i k) (j k)` and
`Err(T n) = ½ Re Tr[T n * ρ₀^{⊗n} + (1 - T n) * ρ₁^{⊗n}]`. Then
`liminf_{n→∞} (1/n) log Err(T n) ≥ inf_{0≤s≤1} log Re Tr[ρ₀^{1-s} ρ₁^s]`.
The matrix powers use real continuous functional calculus, with scalar `0 ^ 0 = 1` at the
endpoints. Logarithms are `ENNReal.log` after `ENNReal.ofReal`, so `log 0 = ⊥`; the infimum
and liminf are in `EReal`. The empty tensor product is the one-dimensional identity, and the
rate at `n = 0` uses the totalized reciprocal `1 / 0 = 0`, which does not affect the liminf.

Source: M. Nussbaum and A. Szkoła, _The Chernoff lower bound for symmetric quantum hypothesis
testing_, Ann. Stat. 37 (2009), 1040–1057, Section 2, Eq. (9), Theorem 2.2.
https://doi.org/10.1214/08-AOS593 -/
public theorem_wanted quantumChernoffLowerBound {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] (ρ₀ ρ₁ : Matrix d d ℂ)
    (hρ₀ : ρ₀.PosSemidef) (hρ₁ : ρ₁.PosSemidef)
    (htr₀ : ρ₀.trace = 1) (htr₁ : ρ₁.trace = 1)
    (T : (n : ℕ) → Matrix (Fin n → d) (Fin n → d) ℂ)
    (hT : ∀ n, T n * T n = T n ∧ (T n).IsHermitian) :
    let tensorPowState (ρ : Matrix d d ℂ) (n : ℕ) :
        Matrix (Fin n → d) (Fin n → d) ℂ :=
      Matrix.of fun i j => ∏ k : Fin n, ρ (i k) (j k)
    let symmTestingErr (n : ℕ) : ℝ :=
      (1 / 2 : ℝ) *
        (Matrix.trace (T n * tensorPowState ρ₀ n +
          (1 - T n) * tensorPowState ρ₁ n)).re
    let quantumChernoffCoeff (s : ℝ) : ℝ :=
      (Matrix.trace (cfc (fun x : ℝ => x ^ (1 - s)) ρ₀ *
        cfc (fun x : ℝ => x ^ s) ρ₁)).re
    let quantumChernoffExponent : EReal :=
      ⨅ s : Set.Icc (0 : ℝ) 1, ENNReal.log (ENNReal.ofReal (quantumChernoffCoeff s))
    let symmTestingRate (n : ℕ) : EReal :=
      ((1 / (n : ℝ) : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (symmTestingErr n))
    quantumChernoffExponent ≤ Filter.liminf symmTestingRate Filter.atTop

end WantedExt.QuantumInformation.QuantumChernoffLowerBoundWanted
