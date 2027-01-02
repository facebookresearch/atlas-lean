/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Null cone of the matrix left–right action
-/

@[expose] public section

open scoped MatrixGroups

namespace Matrix

/-- For an infinite field $K$, $n \ge 2$ and $m \ge 1$, the null cone $\mathcal N(n,m)$
consists of the $m$-tuples of $n \times n$ matrices over $K$ at which every homogeneous
invariant of positive total degree vanishes. An invariant is a polynomial over $K$ in the
matrix entries whose value on every tuple $Y$ is unchanged when each $Y_i$ is replaced by
$A Y_i B^{-1}$ for the same two determinant-one matrices $A,B \in \mathrm{SL}_n(K)$.
Infinitude and the size bounds restrict the domain but are not needed for evaluation.

Source: [H. Derksen and V. Makam, *Polynomial degree bounds for matrix semi-invariants*
(arXiv:1512.03393v1, §1.1, p. 1 and §1.2, p. 3) (not read; unverified)][derksen2017matrix]. -/
def leftRightNullCone (K : Type*) [Field K] [_hK : Infinite K] (n m : ℕ)
    (_hn : 2 ≤ n) (_hm : 1 ≤ m) : Set (Fin m → Matrix (Fin n) (Fin n) K) :=
  {X | ∀ p : MvPolynomial (Fin m × Fin n × Fin n) K,
    0 < p.totalDegree → p.IsHomogeneous p.totalDegree →
    let f (Y : Fin m → Matrix (Fin n) (Fin n) K) := p.eval (fun ⟨i, j, k⟩ ↦ Y i j k)
    (∀ (A B : SL(n, K)) (Y : Fin m → Matrix (Fin n) (Fin n) K),
      f (fun i ↦ A.val * Y i * (B⁻¹).val) = f Y) → f X = 0}

end Matrix
