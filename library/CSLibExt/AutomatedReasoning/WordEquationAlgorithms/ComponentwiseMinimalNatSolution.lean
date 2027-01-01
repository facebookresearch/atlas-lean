/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Minimal

/-!
# Componentwise-minimal natural solutions of integer linear systems

A natural solution of a system $Ax = b$, $Cx \ge d$ with integer coefficients is a solution in
nonnegative integers, and it is componentwise minimal if no other natural solution lies below it
in every coordinate (`IsComponentwiseMinimalNatSolution`). The definition is Mathlib's `Minimal`
for the predicate of being a natural solution, in the coordinatewise order of `Fin r → ℤ`.

## Implementation notes

Vectors are functions `Fin r → ℤ`, natural ones being those with nonnegative values, and the
inequality $Cx \ge d$ is read coordinatewise. `Minimal P x` asks that every `y` with `P y` and
`y ≤ x` satisfy `x ≤ y`, which in the partial order of `Fin r → ℤ` means `y = x`
(`minimal_iff`), as in the source's definition. In the source's setting $r \ge 1$ is the number
of variables; the definition makes sense for every $r$, so it does not assume $r \ge 1$.

## References

* [A. Jeż, *Recompression: a simple and powerful technique for word equations*, arXiv:1203.3705v3
  (2014)][jez2014recompressionv3], §8, the system (5a)–(5b), its natural solutions and their
  partial order, and the definition of minimal solutions before Lemma 36, p. 34; the mixed systems
  $Ax = B$, $Cx \ge D$ of Claim 5, p. 34; published in Journal of the ACM 63(1) (2016), 4:1–4:51
  (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.MinimalSolutions

open Matrix

/-- **Componentwise-minimal natural solution of an integer linear system.** Let $A$ be an
integer $m \times r$ matrix, $C$ an integer $p \times r$ matrix, $b \in \mathbb Z^m$ and
$d \in \mathbb Z^p$. A *natural solution* of the system $Ax = b$, $Cx \ge d$ is a vector
$x \in \mathbb Z_{\ge 0}^r$ with $Ax = b$ and $(Cx)_i \ge d_i$ for every $i$; a block of
constraints with no rows ($m = 0$ or $p = 0$) imposes no condition. A natural solution $x$ is
*componentwise minimal* if every natural solution $y$ with $y_j \le x_j$ for every $j$ equals $x$.
Here this is Mathlib's `Minimal` for the predicate of being a natural solution, in the
coordinatewise order of `Fin r → ℤ`, where `y ≤ x` and `x ≤ y` give `y = x` (`minimal_iff`).

Source: [A. Jeż, *Recompression: a simple and powerful technique for word equations* (§8, the
system (5a)–(5b), its natural solutions, their partial order and the definition of minimal
solutions before Lemma 36, p. 34; the mixed systems of Claim 5, p. 34)][jez2014recompressionv3];
published in Journal of the ACM 63(1) (2016) (not read; unverified). -/
def IsComponentwiseMinimalNatSolution {m p r : ℕ} (A : Matrix (Fin m) (Fin r) ℤ)
    (C : Matrix (Fin p) (Fin r) ℤ) (b : Fin m → ℤ) (d : Fin p → ℤ) (x : Fin r → ℤ) : Prop :=
  Minimal (fun y : Fin r → ℤ => (∀ j, 0 ≤ y j) ∧ A *ᵥ y = b ∧ ∀ i, d i ≤ (C *ᵥ y) i) x

end Cslib.AutomatedReasoning.MinimalSolutions
