/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.MatrixMultiplicationExponent

/-!
# Batches of independent matrix multiplication tensors

`Batch F m n p t s` says that `t` independent copies of the tensor for multiplying an `m × n`
matrix by an `n × p` matrix can be written with `s * t` rank-one terms.

`Batch.iterate` applies such a decomposition recursively. At each level the rank-one terms found
so far come in groups of `t`, and `contract` multiplies a whole group by the tensor with the
`s * t` terms of one batch. Since the tensor of a product format factors (`split_tensor`), after
`d` levels the tensor for multiplying an `m ^ d × n ^ d` matrix by an `n ^ d × p ^ d` matrix has
`s ^ d * t` terms: the factor `t` is paid only once.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.Algebraic.MatrixMultiplicationTensor

open MatrixMultiplicationExponent

universe u

/-- **Batch decompositions.** For a field $F$ and natural numbers $m, n, p, t, s$, this is the
statement that $t$ independent copies of the tensor for multiplying an $m \times n$ matrix by an
$n \times p$ matrix can be written with $s t$ rank-one terms over $F$. The terms are indexed by
`Fin s × Fin t`. With $i, j, k \in \{0, \dots, t - 1\}$ numbering the copies in the three factors,
they add up at $((i, a), (j, b), (k, c))$ to the entry of the matrix multiplication tensor at
$(a, b, c)$ if $i = j = k$, and to $0$ otherwise. -/
def Batch (F : Type u) [Field F] (m n p t s : ℕ) : Prop :=
  ∃ terms : Fin s × Fin t → RankOneTrilinearTerm F (Fin t × MatrixCoordinate m n)
      (Fin t × MatrixCoordinate n p) (Fin t × MatrixCoordinate p m),
    ∀ i j k a b c, (if i = j ∧ j = k then matrixMultiplicationTensor F m n p a b c else 0) =
      ∑ r, (terms r).eval (i, a) (j, b) (k, c)

/-- **Outer coordinates.** View an $m m' \times n n'$ matrix as an $m \times n$ array of blocks of
size $m' \times n'$. The outer coordinate of the entry $(i, j)$ is the position
$(\lfloor i / m' \rfloor, \lfloor j / n' \rfloor)$ of the block that contains it. -/
def outer {m n m' n' : ℕ} (a : MatrixCoordinate (m * m') (n * n')) : MatrixCoordinate m n :=
  ((finProdFinEquiv.symm a.1).1, (finProdFinEquiv.symm a.2).1)

/-- **Inner coordinates.** View an $m m' \times n n'$ matrix as an $m \times n$ array of blocks of
size $m' \times n'$. The inner coordinate of the entry $(i, j)$ is its position
$(i \bmod m', j \bmod n')$ inside the block that contains it. -/
def inner {m n m' n' : ℕ} (a : MatrixCoordinate (m * m') (n * n')) : MatrixCoordinate m' n' :=
  ((finProdFinEquiv.symm a.1).2, (finProdFinEquiv.symm a.2).2)

/-- **The matrix multiplication tensor of a product format factors.** Let $F$ be a field and
$m, n, p, m', n', p'$ natural numbers. The entry at $(a, b, c)$ of the tensor for multiplying an
$m m' \times n n'$ matrix by an $n n' \times p p'$ matrix is the entry of the tensor for
$m \times n$ by $n \times p$ at the outer coordinates of $a$, $b$, $c$ times the entry of the
tensor for $m' \times n'$ by $n' \times p'$ at their inner coordinates. -/
theorem split_tensor (F : Type u) [Field F] {m n p m' n' p' : ℕ}
    (a : MatrixCoordinate (m * m') (n * n')) (b : MatrixCoordinate (n * n') (p * p'))
    (c : MatrixCoordinate (p * p') (m * m')) :
    matrixMultiplicationTensor F (m * m') (n * n') (p * p') a b c =
      matrixMultiplicationTensor F m n p (outer a) (outer b) (outer c) *
      matrixMultiplicationTensor F m' n' p' (inner a) (inner b) (inner c) := by
  have h {x y : ℕ} (i j : Fin (x * y)) : i = j ↔
      (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
        (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 :=
    finProdFinEquiv.symm.injective.eq_iff.symm.trans Prod.ext_iff
  dsimp only [matrixMultiplicationTensor, outer, inner]
  simp only [h]
  rw [ite_zero_mul_ite_zero, one_mul]
  exact if_congr (by tauto) rfl rfl

/-- **Contracting a batch decomposition.** Let $F$ be a field and $T$ the tensor for multiplying an
$m \times n$ matrix by an $n \times p$ matrix over $F$. Let $(u_r, v_r, w_r)$ be $s t$ rank-one
terms that write $t$ independent copies of $T$: the sum $\sum_r u_r(i, a)\, v_r(j, b)\, w_r(k, c)$
is $T(a, b, c)$ if $i = j = k$, and $0$ otherwise. Then for all $x, y, z \in F^t$ and all matrix
coordinates $a, b, c$,
$$\Bigl(\sum_i x_i y_i z_i\Bigr)\, T(a, b, c) = \sum_r \Bigl(\sum_i x_i u_r(i, a)\Bigr)
\Bigl(\sum_j y_j v_r(j, b)\Bigr) \Bigl(\sum_k z_k w_r(k, c)\Bigr).$$ -/
theorem contract {F : Type u} [Field F] {m n p t s : ℕ}
    (P : Fin s × Fin t → RankOneTrilinearTerm F (Fin t × MatrixCoordinate m n)
      (Fin t × MatrixCoordinate n p) (Fin t × MatrixCoordinate p m))
    (hP : ∀ i j k a b c, (if i = j ∧ j = k then matrixMultiplicationTensor F m n p a b c else 0) =
      ∑ r, (P r).eval (i, a) (j, b) (k, c))
    (x y z : Fin t → F) (a : MatrixCoordinate m n) (b : MatrixCoordinate n p)
    (c : MatrixCoordinate p m) :
    (∑ i, x i * y i * z i) * matrixMultiplicationTensor F m n p a b c =
      ∑ r, (∑ i, x i * (P r).left (i, a)) * (∑ j, y j * (P r).middle (j, b)) *
        (∑ k, z k * (P r).right (k, c)) := by
  calc
    _ = ∑ i, ∑ j, ∑ k, x i * y j * z k *
        (if i = j ∧ j = k then matrixMultiplicationTensor F m n p a b c else 0) := by
      simp [ite_and, mul_ite, Finset.sum_mul]
    _ = _ := by
      conv_lhs => simp only [hP, Finset.mul_sum]
      conv_lhs =>
        enter [2, i, 2, j]
        rw [Finset.sum_comm]
      conv_lhs =>
        enter [2, i]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_mul, Finset.sum_mul]
      simp only [Finset.mul_sum, Finset.sum_mul, RankOneTrilinearTerm.eval]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

/-- **Iterating a batch decomposition.** Let $F$ be a field and $t \ge 1$. If $t$ independent
copies of the tensor for multiplying an $m \times n$ matrix by an $n \times p$ matrix can be
written with $s t$ rank-one terms over $F$, then for every natural number $d$ the tensor for
multiplying an $m^d \times n^d$ matrix by an $n^d \times p^d$ matrix can be written with $s^d t$
rank-one terms over $F$, indexed here by `Fin (s ^ d) × Fin t`. -/
theorem Batch.iterate {F : Type u} [Field F] {m n p t s : ℕ} (ht : 0 < t)
    (h : Batch F m n p t s) (d : ℕ) :
    ∃ w : Fin (s ^ d) × Fin t → RankOneTrilinearTerm F (MatrixCoordinate (m ^ d) (n ^ d))
      (MatrixCoordinate (n ^ d) (p ^ d)) (MatrixCoordinate (p ^ d) (m ^ d)),
      ∀ a b c, matrixMultiplicationTensor F (m ^ d) (n ^ d) (p ^ d) a b c =
        ∑ r, (w r).eval a b c := by
  obtain ⟨P, hP⟩ := h
  induction d with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, pow_zero]
    let j : Fin t := ⟨0, ht⟩
    refine ⟨fun r => ⟨fun _ => if r.2 = j then 1 else 0, fun _ => 1, fun _ => 1⟩, ?_⟩
    intro a b c
    rw [Fintype.sum_prod_type]
    simp [matrixMultiplicationTensor, RankOneTrilinearTerm.eval, Subsingleton.elim a.2 b.1,
      Subsingleton.elim b.2 c.1, Subsingleton.elim c.2 a.1]
  | succ d ih =>
    obtain ⟨w, hw⟩ := ih
    rw [pow_succ, pow_succ, pow_succ, pow_succ]
    let e : (Fin (s ^ d) × (Fin s × Fin t)) ≃ Fin (s ^ d * s) × Fin t :=
      (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))
    let v (r : Fin (s ^ d) × (Fin s × Fin t)) : RankOneTrilinearTerm F
        (MatrixCoordinate (m ^ d * m) (n ^ d * n)) (MatrixCoordinate (n ^ d * n) (p ^ d * p))
        (MatrixCoordinate (p ^ d * p) (m ^ d * m)) :=
      ⟨fun a => ∑ i, (w (r.1, i)).left (outer a) * (P r.2).left (i, inner a),
       fun b => ∑ i, (w (r.1, i)).middle (outer b) * (P r.2).middle (i, inner b),
       fun c => ∑ i, (w (r.1, i)).right (outer c) * (P r.2).right (i, inner c)⟩
    refine ⟨fun r => v (e.symm r), ?_⟩
    intro a b c
    rw [split_tensor, hw, Fintype.sum_prod_type, Finset.sum_mul, ← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro r _
    exact contract P hP (fun i => (w (r, i)).left (outer a))
      (fun i => (w (r, i)).middle (outer b)) (fun i => (w (r, i)).right (outer c))
      (inner a) (inner b) (inner c)

end Cslib.Complexity.Algebraic.MatrixMultiplicationTensor
