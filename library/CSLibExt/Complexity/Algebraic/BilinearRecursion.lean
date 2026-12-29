/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CircuitComposition
public import CSLibExt.Complexity.Algebraic.MatrixMultiplication
public import CSLibExt.Complexity.Algebraic.MatrixMultiplicationExponent

/-!
# Recursive bilinear matrix-multiplication circuits

Given a trilinear decomposition of `q`-by-`q` matrix multiplication, the block
encoder forms, for each term, the two block linear combinations of the input
matrices, the block decoder reassembles the per-term outputs into the output
blocks, and `recursiveCircuit` iterates the construction to multiply
`q ^ k`-by-`q ^ k` matrices: encode, run one recursive copy per term in
parallel, decode.
-/

set_option autoImplicit false

universe u v w v'

namespace Cslib.Complexity.Algebraic

@[expose] public section

/-- For each term, the two block linear combinations of the input matrices (the
left and middle factors). -/
noncomputable def blockEncoder {F : Type u} [Field F] {q : ℕ}
    (terms : List (MatrixMultiplicationExponent.RankOneTrilinearTerm F
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q))) (k : ℕ) :
    ArithmeticCircuit F
      ((Fin (q ^ (k + 1)) × Fin (q ^ (k + 1))) ⊕
        (Fin (q ^ (k + 1)) × Fin (q ^ (k + 1))))
      (Fin terms.length ×
        ((Fin (q ^ k) × Fin (q ^ k)) ⊕ (Fin (q ^ k) × Fin (q ^ k)))) :=
  ArithmeticCircuit.linearCombination
    (fun
      | (t, Sum.inl (a, c)), x => (terms[t]).left x
      | (t, Sum.inr (c, b)), y => (terms[t]).middle y)
    (fun
      | (_t, Sum.inl (a, c)), x =>
        Sum.inl ((finPowSuccEquiv q k).symm (x.1, a),
          (finPowSuccEquiv q k).symm (x.2, c))
      | (_t, Sum.inr (c, b)), y =>
        Sum.inr ((finPowSuccEquiv q k).symm (y.1, c),
          (finPowSuccEquiv q k).symm (y.2, b)))

/-- Reassemble per-term outputs into output blocks. The third factor is read at
the transposed coordinate `((e L).1, (e I).1)`, not `((e I).1, (e L).1)`,
because the provider's tensor is cyclic (its contraction reads `(k, i)` for
output `(i, k)`); the untransposed read is wrong for `q >= 2, k >= 1`. -/
noncomputable def blockDecoder {F : Type u} [Field F] {q : ℕ}
    (terms : List (MatrixMultiplicationExponent.RankOneTrilinearTerm F
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q))) (k : ℕ) :
    ArithmeticCircuit F
      (Fin terms.length × (Fin (q ^ k) × Fin (q ^ k)))
      (Fin (q ^ (k + 1)) × Fin (q ^ (k + 1))) :=
  ArithmeticCircuit.linearCombination
    (fun (I, L) t =>
      (terms[t]).right (((finPowSuccEquiv q k) L).1, ((finPowSuccEquiv q k) I).1))
    (fun (I, L) t =>
      (t, (((finPowSuccEquiv q k) I).2, ((finPowSuccEquiv q k) L).2)))

/-- The `k`-fold block recursion of a fixed trilinear decomposition: encode the
two `q^(k+1)`-block matrices per term, run `terms.length` copies of the level-`k`
circuit in parallel, and decode. At level 0 it is the one-gate outer-product
circuit. Correctness is the companion theorem `recursiveCircuit_isMatrixMultiplication`
(companion stage). -/
noncomputable def recursiveCircuit {F : Type u} [Field F] {q : ℕ}
    (terms : List (MatrixMultiplicationExponent.RankOneTrilinearTerm F
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q))) :
    (k : ℕ) → MatrixArithmeticCircuit F (q ^ k) (q ^ k) (q ^ k)
  | 0 => outerMatrixCircuit F 1 1
  | k + 1 => (blockDecoder terms k).subst
      (((recursiveCircuit terms k).parallel terms.length).subst
        (blockEncoder terms k))

/-- The `q`-by-`q` matrix of entries at position `(a, b)` within each block. -/
private def blockSlice {F : Type u} {q k : ℕ}
    (A : Matrix (Fin (q ^ (k + 1))) (Fin (q ^ (k + 1))) F)
    (a b : Fin (q ^ k)) : Matrix (Fin q) (Fin q) F :=
  Matrix.of fun i j => A ((finPowSuccEquiv q k).symm (i, a))
    ((finPowSuccEquiv q k).symm (j, b))

/-- The linear combination of the blocks of either input with coefficients `f`. -/
private noncomputable def encodeBlock {F : Type u} [Mul F] [AddCommMonoid F] {q k : ℕ}
    (f : MatrixMultiplicationExponent.MatrixCoordinate q q → F)
    (A : Matrix (Fin (q ^ (k + 1))) (Fin (q ^ (k + 1))) F) :
    Matrix (Fin (q ^ k)) (Fin (q ^ k)) F :=
  Matrix.of fun a b => ∑ x, f x * blockSlice A a b x.1 x.2

/-- The encoder's output at copy `t` is the matrix input of the two encoded
block matrices. -/
private theorem evaluate_blockEncoder {F : Type u} [Field F] {q : ℕ}
    (terms : List (MatrixMultiplicationExponent.RankOneTrilinearTerm F
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q))) (k : ℕ)
    (A B : Matrix (Fin (q ^ (k + 1))) (Fin (q ^ (k + 1))) F)
    (t : Fin terms.length)
    (p : (Fin (q ^ k) × Fin (q ^ k)) ⊕ (Fin (q ^ k) × Fin (q ^ k))) :
    (blockEncoder terms k).evaluate (matrixInput A B) (t, p) =
      matrixInput (encodeBlock (terms[t]).left A) (encodeBlock (terms[t]).middle B) p := by
  rw [blockEncoder, ArithmeticCircuit.evaluate_linearCombination]
  rcases p with ⟨a, c⟩ | ⟨c, b⟩ <;> rfl

/-- Factor the two input entries out of the sum over rank-one terms. -/
private theorem sum_weighted_terms {F : Type u} [NonUnitalCommSemiring F]
    {X : Type v} {Y : Type w} {Z : Type v'}
    (terms : List (MatrixMultiplicationExponent.RankOneTrilinearTerm F X Y Z))
    (x : X) (y : Y) (z : Z) (a b : F) :
    (∑ t : Fin terms.length, (terms[t]).right z *
      ((terms[t]).left x * a * ((terms[t]).middle y * b))) =
      (terms.map fun term ↦ term.eval x y z).sum * a * b := by
  rw [← Fin.sum_univ_fun_getElem, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold MatrixMultiplicationExponent.RankOneTrilinearTerm.eval
  ac_rfl

/-- Summing the slice products over the inner position recovers an entry of `A * B`. -/
private theorem sum_slice_mul {F : Type u} [Mul F] [AddCommMonoid F] {q k : ℕ}
    (A B : Matrix (Fin (q ^ (k + 1))) (Fin (q ^ (k + 1))) F)
    (i l : Fin q) (a b : Fin (q ^ k)) :
    (∑ c, (blockSlice A a c * blockSlice B c b) i l) =
      (A * B) ((finPowSuccEquiv q k).symm (i, a)) ((finPowSuccEquiv q k).symm (l, b)) := by
  simp only [Matrix.mul_apply, blockSlice, Matrix.of_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [← Equiv.sum_comp (finPowSuccEquiv q k).symm, Fintype.sum_prod_type]

/-- The recursive circuit computes matrix multiplication whenever `terms` is a
trilinear decomposition of the `q`-by-`q` multiplication tensor. -/
theorem recursiveCircuit_isMatrixMultiplication {F : Type u} [Field F] {q : ℕ}
    (terms : List (MatrixMultiplicationExponent.RankOneTrilinearTerm F
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q)))
    (hterms : ∀ a b c, MatrixMultiplicationExponent.squareMatrixMultiplicationTensor F q a b c =
      (terms.map fun term ↦ term.eval a b c).sum)
    (k : ℕ) : IsMatrixMultiplication (recursiveCircuit terms k) := by
  induction k with
  | zero => exact outerMatrixCircuit_correct 1 1
  | succ k ih =>
      intro A B I L
      obtain ⟨⟨i, a⟩, rfl⟩ := (finPowSuccEquiv q k).symm.surjective I
      obtain ⟨⟨l, b⟩, rfl⟩ := (finPowSuccEquiv q k).symm.surjective L
      rw [recursiveCircuit, ← sum_slice_mul]
      simp only [IsMatrixMultiplication] at ih
      simp only [blockDecoder, ArithmeticCircuit.evaluate_subst,
        ArithmeticCircuit.evaluate_linearCombination, ArithmeticCircuit.evaluate_parallel,
        evaluate_blockEncoder, ih, Equiv.apply_symm_apply]
      -- Group by inner position `c` to decode one slice product at a time.
      conv_lhs => simp only [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← MatrixMultiplicationExponent.matrixMultiplicationTensorContraction_eq_mul,
        MatrixMultiplicationExponent.matrixMultiplicationTensorContraction]
      simp only [encodeBlock, Matrix.of_apply, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [sum_weighted_terms, ← hterms,
        MatrixMultiplicationExponent.squareMatrixMultiplicationTensor]

/-- Any rank bound on the `q`-by-`q` tensor yields recursive multiplication
circuits of every size `q ^ k` with at most `r` recursive products per level. -/
theorem exists_recursiveCircuit_isMatrixMultiplication {F : Type u} [Field F]
    {q r : ℕ}
    (h : MatrixMultiplicationExponent.HasTrilinearRankAtMost
      (MatrixMultiplicationExponent.squareMatrixMultiplicationTensor F q) r) (k : ℕ) :
    ∃ terms : List (MatrixMultiplicationExponent.RankOneTrilinearTerm F
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q)
      (MatrixMultiplicationExponent.MatrixCoordinate q q)), terms.length ≤ r ∧
      IsMatrixMultiplication (recursiveCircuit terms k) := by
  obtain ⟨terms, hlength, hterms⟩ := h
  exact ⟨terms, hlength, recursiveCircuit_isMatrixMultiplication terms hterms k⟩

end

end Cslib.Complexity.Algebraic
