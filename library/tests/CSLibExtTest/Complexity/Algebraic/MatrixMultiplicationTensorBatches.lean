/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.MatrixMultiplicationTensorBatches

/-!
# Tests for batches of independent matrix multiplication tensors
-/

set_option autoImplicit false

open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent
open Cslib.Complexity.Algebraic.MatrixMultiplicationTensor

-- A `6 × 8` matrix as a `2 × 4` array of `3 × 2` blocks: the entry `(5, 2)` lies in the block
-- `(1, 1)`, at position `(2, 0)` inside it.
example : outer (m := 2) (n := 4) (m' := 3) (n' := 2) (5, 2) = (1, 1) := by decide

example : inner (m := 2) (n := 4) (m' := 3) (n' := 2) (5, 2) = (2, 0) := by decide

-- A batch of one copy is an ordinary decomposition.
example {F : Type} [Field F] {m n p s : ℕ}
    (w : Fin s → RankOneTrilinearTerm F (MatrixCoordinate m n) (MatrixCoordinate n p)
      (MatrixCoordinate p m))
    (hw : ∀ a b c, matrixMultiplicationTensor F m n p a b c = ∑ r, (w r).eval a b c) :
    Batch F m n p 1 s := by
  refine ⟨fun r => ⟨fun x => (w r.1).left x.2, fun y => (w r.1).middle y.2,
    fun z => (w r.1).right z.2⟩, fun i j k a b c => ?_⟩
  simp [Subsingleton.elim i j, Subsingleton.elim j k, hw, Fintype.sum_prod_type,
    RankOneTrilinearTerm.eval]

-- Two independent products of a `1 × 2` by a `2 × 1` matrix, with one term per scalar product.
private theorem dot_batch (F : Type) [Field F] : Batch F 1 2 1 2 2 := by
  refine ⟨fun r => ⟨fun x => if x.1 = r.2 ∧ x.2.2 = r.1 then 1 else 0,
    fun y => if y.1 = r.2 ∧ y.2.1 = r.1 then 1 else 0,
    fun z => if z.1 = r.2 then 1 else 0⟩, fun i j k a b c => ?_⟩
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨c₁, c₂⟩ := c
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases a₂ <;> fin_cases b₁ <;>
    simp [matrixMultiplicationTensor, RankOneTrilinearTerm.eval, Fintype.sum_prod_type,
      Subsingleton.elim b₂ c₁, Subsingleton.elim c₂ a₁]

-- Iterating it writes the product of a `1 × 2 ^ d` by a `2 ^ d × 1` matrix with `2 ^ d * 2` terms.
example (F : Type) [Field F] (d : ℕ) :
    ∃ w : Fin (2 ^ d) × Fin 2 → RankOneTrilinearTerm F (MatrixCoordinate (1 ^ d) (2 ^ d))
      (MatrixCoordinate (2 ^ d) (1 ^ d)) (MatrixCoordinate (1 ^ d) (1 ^ d)),
      ∀ a b c, matrixMultiplicationTensor F (1 ^ d) (2 ^ d) (1 ^ d) a b c =
        ∑ r, (w r).eval a b c :=
  (dot_batch F).iterate two_pos d

-- `Batch.iterate` needs a copy: the batch of no copies exists, but no empty sum is the tensor.
example : Batch ℚ 1 1 1 0 0 ∧ ¬ ∃ w : Fin (0 ^ 1) × Fin 0 → RankOneTrilinearTerm ℚ
      (MatrixCoordinate (1 ^ 1) (1 ^ 1)) (MatrixCoordinate (1 ^ 1) (1 ^ 1))
      (MatrixCoordinate (1 ^ 1) (1 ^ 1)),
      ∀ a b c, matrixMultiplicationTensor ℚ (1 ^ 1) (1 ^ 1) (1 ^ 1) a b c =
        ∑ r, (w r).eval a b c :=
  ⟨⟨fun r => r.2.elim0, fun i => i.elim0⟩, fun ⟨w, hw⟩ => by
    simpa [matrixMultiplicationTensor] using hw (0, 0) (0, 0) (0, 0)⟩
