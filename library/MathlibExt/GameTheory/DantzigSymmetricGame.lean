/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SymmetricZeroSumGame
public import Mathlib.Data.Matrix.Block

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Dantzig's symmetric game of a linear program

For a matrix `A` and vectors `b` and `c` over a linearly ordered field, the data of the primal
program `min {cᵀx : Ax ≥ b, x ≥ 0}` and its dual `max {yᵀb : yᵀA ≤ cᵀ, y ≥ 0}`, Dantzig's game is
the symmetric zero-sum game with the skew-symmetric block payoff matrix
`[[0, A, -b], [-Aᵀ, 0, c], [bᵀ, -cᵀ, 0]]`. A mixed strategy `(y, x, t)` solves it exactly when
`tb ≤ Ax`, `yᵀA ≤ tcᵀ` and `cᵀx ≤ yᵀb`.

`dantzigGame` states the matrix, its skew-symmetry and this characterization at once.

## Implementation notes

* The actions are indexed by `(M ⊕ N) ⊕ Unit`: the rows of `A`, its columns, and one more action
  for `t`. The matrix is built with `Matrix.fromBlocks` twice.
* Solutions are `IsSymmetricZeroSumSolution`, Adler's condition `Pz ≥ 0` on a mixed strategy `z`.

## References

* Ilan Adler, *The equivalence of linear programs and zero-sum games*, International Journal of
  Game Theory 42(1) (2013), 165–177, equations (3)–(5), p. 166.
* George B. Dantzig, *A proof of the equivalence of the programming problem and the game
  problem*, in T. C. Koopmans (ed.), *Activity Analysis of Production and Allocation*, Wiley,
  1951 (not read).
-/

@[expose] public section

open Matrix Convexity

namespace MathlibExt.GameTheory

variable {K M N : Type*} [Field K]

-- The block payoff matrix `[[0, A, -b], [-Aᵀ, 0, c], [bᵀ, -cᵀ, 0]]` of Dantzig's game.
@[nolint docBlame]
def dantzigMatrix (A : Matrix M N K) (b : M → K) (c : N → K) :
    Matrix ((M ⊕ N) ⊕ Unit) ((M ⊕ N) ⊕ Unit) K :=
  fromBlocks (fromBlocks 0 A (-Aᵀ) 0) (of fun i _ => Sum.elim (-b) c i)
    (of fun _ j => Sum.elim b (-c) j) 0

-- Dantzig's matrix is skew-symmetric.
theorem dantzigMatrix_transpose (A : Matrix M N K) (b : M → K) (c : N → K) :
    (dantzigMatrix A b c)ᵀ = -dantzigMatrix A b c := by
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [dantzigMatrix]

variable [Fintype M] [Fintype N]

-- The payoff vector of Dantzig's matrix against weights `w`, block by block.
theorem dantzigMatrix_mulVec (A : Matrix M N K) (b : M → K) (c : N → K)
    (w : (M ⊕ N) ⊕ Unit → K) :
    dantzigMatrix A b c *ᵥ w =
      Sum.elim
        (Sum.elim (fun i => (A *ᵥ fun j => w (.inl (.inr j))) i - w (.inr ()) * b i)
          (fun j => w (.inr ()) * c j - ((fun i => w (.inl (.inl i))) ᵥ* A) j))
        (fun _ => (fun i => w (.inl (.inl i))) ⬝ᵥ b - c ⬝ᵥ fun j => w (.inl (.inr j))) := by
  funext k
  rcases k with (i | j) | u
  · simp [dantzigMatrix, mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, mul_comm]
  · simp [dantzigMatrix, mulVec, vecMul, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg,
      mul_comm]
    ring
  · simp [dantzigMatrix, mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, mul_comm]

variable [LinearOrder K] [IsStrictOrderedRing K]

-- A mixed strategy `(y, x, t)` solves Dantzig's game exactly when `tb ≤ Ax`, `yᵀA ≤ tcᵀ` and
-- `cᵀx ≤ yᵀb`.
theorem isSymmetricZeroSumSolution_dantzigMatrix_iff (A : Matrix M N K) (b : M → K) (c : N → K)
    (z : StdSimplex K ((M ⊕ N) ⊕ Unit)) :
    IsSymmetricZeroSumSolution (dantzigMatrix A b c) z ↔
      z.weights (.inr ()) • b ≤ A *ᵥ (fun j => z.weights (.inl (.inr j))) ∧
      (fun i => z.weights (.inl (.inl i))) ᵥ* A ≤ z.weights (.inr ()) • c ∧
      c ⬝ᵥ (fun j => z.weights (.inl (.inr j))) ≤ (fun i => z.weights (.inl (.inl i))) ⬝ᵥ b := by
  rw [IsSymmetricZeroSumSolution, and_iff_right (dantzigMatrix_transpose A b c),
    dantzigMatrix_mulVec]
  simp only [Pi.le_def, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, sub_nonneg,
    Pi.smul_apply, smul_eq_mul, forall_const, and_assoc]

-- The value is the payoff matrix over the actions `(M ⊕ N) ⊕ Unit`, built with
-- `Matrix.fromBlocks`; a mixed strategy is a `StdSimplex` and a solution an
-- `IsSymmetricZeroSumSolution`.
/-- **Dantzig's symmetric game of a linear program.** Let $K$ be a linearly ordered field, and
let $A \in K^{M \times N}$, $b \in K^M$ and $c \in K^N$ for finite index sets $M$ and $N$: the
data of the primal program $\min\{c^{\mathsf T}x : Ax \ge b,\ x \ge 0\}$ and its dual
$\max\{y^{\mathsf T}b : y^{\mathsf T}A \le c^{\mathsf T},\ y \ge 0\}$. Dantzig's game is the
symmetric zero-sum game with the payoff matrix

$$
P = \begin{pmatrix}
0 & A & -b \\
-A^{\mathsf T} & 0 & c \\
b^{\mathsf T} & -c^{\mathsf T} & 0
\end{pmatrix},
$$

which is skew-symmetric: $P^{\mathsf T} = -P$. A mixed strategy $(y, x, t)$ solves it exactly
when $tb \le Ax$, $y^{\mathsf T}A \le tc^{\mathsf T}$ and $c^{\mathsf T}x \le y^{\mathsf T}b$.

A mixed strategy is a vector of nonnegative weights summing to $1$, with weights $y$, $x$ and $t$
on the three blocks; the vector inequalities are componentwise.

Source claims: Adler writes this matrix as his (4) for the primal–dual pair (1)–(2), over
$\mathbb R$ and with numbered actions, and the conditions on a solution $(\bar y, \bar x, \bar t)$
as his (5): the block form of $Pz \ge 0$, with $z \ge 0$ and $e^{\mathsf T}z = 1$, where a
solution of a symmetric game is a vector satisfying his (3). He attributes the game to Dantzig
(1951).

Source: I. Adler, *The equivalence of linear programs and zero-sum games*, International Journal
of Game Theory 42(1) (2013), 165–177, equations (3)–(5) (p. 166), read in the copy on the
author's page; G. B. Dantzig, *A proof of the equivalence of the programming problem and the game
problem*, in T. C. Koopmans (ed.), *Activity Analysis of Production and Allocation*, Wiley, 1951
(not read). The expansion of $Pz \ge 0$ into the three inequalities is derived here. -/
def dantzigGame (A : Matrix M N K) (b : M → K) (c : N → K) :
    {P : Matrix ((M ⊕ N) ⊕ Unit) ((M ⊕ N) ⊕ Unit) K //
      P = fromBlocks (fromBlocks 0 A (-Aᵀ) 0) (of fun i _ => Sum.elim (-b) c i)
        (of fun _ j => Sum.elim b (-c) j) 0 ∧
      Pᵀ = -P ∧
      ∀ z : StdSimplex K ((M ⊕ N) ⊕ Unit),
        IsSymmetricZeroSumSolution P z ↔
          z.weights (.inr ()) • b ≤ A *ᵥ (fun j => z.weights (.inl (.inr j))) ∧
          (fun i => z.weights (.inl (.inl i))) ᵥ* A ≤ z.weights (.inr ()) • c ∧
          c ⬝ᵥ (fun j => z.weights (.inl (.inr j))) ≤
            (fun i => z.weights (.inl (.inl i))) ⬝ᵥ b} :=
  ⟨dantzigMatrix A b c, rfl, dantzigMatrix_transpose A b c,
    isSymmetricZeroSumSolution_dantzigMatrix_iff A b c⟩

end MathlibExt.GameTheory
