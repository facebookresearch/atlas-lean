/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Trace.Basic

/-!
# Qudit Pauli operators over a finite field

For a finite field `F` of characteristic `p`, with trace `tr : F → ZMod p` and
`ω = exp (2 π i / p)`, the shift `X(a) |x⟩ = |x + a⟩` and the clock `Z(b) |x⟩ = ω ^ tr (b x) |x⟩`
on `ℂ ^ F`, and their tensor products `X(a) Z(b)` on `n` qudits.

## References

* A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
  finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070v2,
  Section II.
-/

@[expose] public section

namespace MathlibExt.QuantumInformation.QuditPauli

/-- The complex number `ω = exp (2 π i / p)`. -/
noncomputable def omega (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / p)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The shift `X(a)` on `ℂ ^ F`: `X(a) |x⟩ = |x + a⟩`. The entry in row `y` and column `x` is the
coefficient of `|y⟩` in `X(a) |x⟩`. -/
noncomputable def quditX (a : F) : Matrix F F ℂ :=
  Matrix.of fun y x => if y = x + a then 1 else 0

/-- The clock operator `Z(b)` on `ℂ ^ F`: `Z(b) |x⟩ = ω ^ tr (b x) |x⟩`, where
`tr = Algebra.trace (ZMod p) F` is the field trace and `ω = omega p`; the exponent is read in
`ℕ` through `ZMod.val`. -/
noncomputable def quditZ (p : ℕ) [Algebra (ZMod p) F] (b : F) : Matrix F F ℂ :=
  Matrix.diagonal fun x => omega p ^ (Algebra.trace (ZMod p) F (b * x)).val

/-- The `n`-qudit operator `X(a) Z(b) = X(a₁) Z(b₁) ⊗ ⋯ ⊗ X(aₙ) Z(bₙ)` on
`(ℂ ^ F) ^ ⊗ n = ℂ ^ (Fin n → F)`: its entry at `(y, x)` is the product over the sites `i` of
the entries of `X(aᵢ) Z(bᵢ)` at `(yᵢ, xᵢ)`. -/
noncomputable def quditPauli (p : ℕ) [Algebra (ZMod p) F] {n : ℕ} (a b : Fin n → F) :
    Matrix (Fin n → F) (Fin n → F) ℂ :=
  Matrix.of fun y x => ∏ i, (quditX (a i) * quditZ p (b i)) (y i) (x i)

end MathlibExt.QuantumInformation.QuditPauli
