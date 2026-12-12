/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Quantum.BlockEncoding
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Polynomial.Chebyshev

@[expose] public section

open scoped Matrix Kronecker

namespace MathlibExt.QuantumInformation.QubitizationWanted

open MathlibExt.Quantum.BlockEncoding

set_option autoImplicit false

/-- The walk projector `Π = |o⟩⟨o| ⊗ I` onto the reference ancilla basis state indexed by `o`. -/
def walkProj {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (o : κ) : Matrix (κ × ι) (κ × ι) ℂ :=
  Matrix.single o o 1 ⊗ₖ (1 : Matrix ι ι ℂ)

/-- For a matrix `U` on the finite ancilla and system registers and a reference ancilla basis
state `|o⟩`, put `Π = |o⟩⟨o| ⊗ I`. The walk operator is `W = (2 * Π - 1) * U`. -/
def walkOp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (o : κ) (U : Matrix (κ × ι) (κ × ι) ℂ) : Matrix (κ × ι) (κ × ι) ℂ :=
  (2 • walkProj o - 1) * U

/-- The embedded vector `|o⟩ ⊗ v`: `v` in the ancilla block indexed by `o`, `0` elsewhere. -/
def embedVec {ι κ : Type*} [DecidableEq κ] (o : κ) (v : ι → ℂ) : (κ × ι) → ℂ :=
  fun p => if p.1 = o then v p.2 else 0

/-- Let `U` be a matrix on the finite ancilla and system registers, `v` a system vector, `|o⟩`
a reference ancilla basis state, and `a` a real number. With `Π = |o⟩⟨o| ⊗ I`, the vector is
`((1 - Π) * U) *ᵥ (|o⟩ ⊗ v) / √(1 - a ^ 2)`. The square root is real and division by zero
gives the zero vector. -/
noncomputable def orthVec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (o : κ) (U : Matrix (κ × ι) (κ × ι) ℂ) (v : ι → ℂ) (a : ℝ) : (κ × ι) → ℂ :=
  (√(1 - a ^ 2))⁻¹ • ((1 - walkProj o) * U) *ᵥ (embedVec o v)

end MathlibExt.QuantumInformation.QubitizationWanted
