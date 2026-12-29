/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Setoid.Partition

/-!
# Rational piecewise affine maps

A finite partition of the real input space determines which affine formula applies
at each point. A finite system of affine inequalities describes each piece.
The coefficients in both the inequalities and the formulas are rational, including
the constant terms. The input and output dimensions may differ.

The ATLAS formulation takes both dimensions to be positive. Each inequality can
be strict or weak, so a piece can include one boundary face and exclude another.
Every point, including each boundary point, belongs to exactly one piece.
Continuity across pieces is not required.

## References

* [B. Poonen, *Undecidable problems: a sampler*, in *Interpreting Gödel: Critical Essays*,
  Cambridge University Press, 2014 (arXiv:1204.0299v2, §10.1, p. 17,
  opening paragraph)][poonen2014undecidable].
-/

open scoped Matrix

namespace Function

/-- **Rational piecewise affine map.** A map from $\mathbb{R}^n$ to $\mathbb{R}^m$ is rational
piecewise affine if its entire domain has a finite partition into nonempty pieces with
the following properties. Each piece is exactly the solution set of finitely many rational
affine inequalities. On that piece one fixed rational matrix $A$ and rational vector $b$
give the value $Ax+b$ at every real input.

Here both dimensions are positive and may differ. The ATLAS formulation allows each
inequality to be weak or strict. The two finite sets of pairs $(c,d)$ list the rows
$c^\top x+d \le 0$ and $c^\top x+d < 0$ respectively. Either set may be empty.
Each boundary point belongs to exactly one piece.

Source: [B. Poonen, *Undecidable problems: a sampler*, in *Interpreting Gödel: Critical
Essays*, Cambridge University Press, 2014 (arXiv:1204.0299v2, §10.1, p. 17,
opening paragraph)][poonen2014undecidable]. -/
@[expose] public def IsRationalPiecewiseAffine {n m : ℕ} (f : (Fin n → ℝ) → Fin m → ℝ) : Prop :=
  0 < n ∧ 0 < m ∧
    ∃ P : Finset (Set (Fin n → ℝ)), Setoid.IsPartition (↑P : Set (Set (Fin n → ℝ))) ∧
      ∀ U ∈ P,
        (∃ weak strict : Finset ((Fin n → ℚ) × ℚ), ∀ x, x ∈ U ↔
          (∀ p ∈ weak, (fun j => (p.1 j : ℝ)) ⬝ᵥ x + (p.2 : ℝ) ≤ 0) ∧
          (∀ p ∈ strict, (fun j => (p.1 j : ℝ)) ⬝ᵥ x + (p.2 : ℝ) < 0)) ∧
        ∃ A : Matrix (Fin m) (Fin n) ℚ, ∃ b : Fin m → ℚ,
          ∀ x ∈ U, f x = A.map (fun q => (q : ℝ)) *ᵥ x + (fun i => (b i : ℝ))

end Function
