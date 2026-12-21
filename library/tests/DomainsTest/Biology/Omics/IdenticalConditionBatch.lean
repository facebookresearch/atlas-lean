/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.IdenticalConditionBatch
import Mathlib.Tactic.NormNum

/-!
# Tests for identical condition and batch columns

Three samples have intercept column `1` and nonconstant identical condition and batch columns.
The examples apply the rank and transfer conclusions, check both coefficient changes, and
verify the fixed intercept, distinct coefficient vectors with the same nonconstant predictor,
and the zero-transfer boundary.

Sources: Love, Anders and Huber, DESeq2 1.46.0, "Model matrix not full rank", subsection
"Linear combinations"
(https://bioconductor.org/packages/3.20/bioc/vignettes/DESeq2/inst/doc/DESeq2.html);
Holmes and Huber, §8.7.1, equation 8.1, with the interaction omitted
(https://web.stanford.edu/class/bios221/book/08-chap.html#sec-countdata-lm);
Axler, *Linear Algebra Done Right*, 4th ed., §3B, Definition 3.11 and Theorem 3.21
(https://linear.axler.net/LADR4e.pdf). The finite sample index supplies the finite-dimensional
setting for rank–nullity; no independence of the remaining columns is assumed.
-/

namespace DomainsTest.Biology.IdenticalConditionBatch

private def design : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1, 1, 1; 1, 2, 2]

private theorem intercept : ∀ i, design i 0 = 1 := by
  intro i
  fin_cases i <;> rfl

private theorem identical : ∀ i, design i 1 = design i 2 := by
  intro i
  fin_cases i <;> rfl

example : design.rank < 3 :=
  (WantedExt.Biology.IdenticalConditionBatchWanted.rank_lt_three_and_nonidentifiable
    3 design intercept identical).1

example : design.mulVec ![2, 5, 4] = design.mulVec ![2, 3, 6] ∧
    (5 : ℝ) ≠ 3 ∧ (4 : ℝ) ≠ 6 := by
  have h :=
    (WantedExt.Biology.IdenticalConditionBatchWanted.rank_lt_three_and_nonidentifiable
      3 design intercept identical).2 ![2, 3, 6] 2 (by norm_num)
  convert h using 1 <;> norm_num

example : (![2, 5, 4] : Fin 3 → ℝ) 0 = (![2, 3, 6] : Fin 3 → ℝ) 0 := rfl

example : (![2, 5, 4] : Fin 3 → ℝ) ≠ ![2, 3, 6] ∧
    design.mulVec ![2, 5, 4] = design.mulVec ![2, 3, 6] := by
  have h :=
    (WantedExt.Biology.IdenticalConditionBatchWanted.rank_lt_three_and_nonidentifiable
      3 design intercept identical).2 ![2, 3, 6] 2 (by norm_num)
  refine ⟨?_, ?_⟩
  · intro heq
    have hcoord := congrFun heq 1
    norm_num at hcoord
  · convert h.1 using 1
    norm_num

example : design.mulVec ![2, 3, 6] = ![2, 11, 20] := by
  ext i
  fin_cases i <;> norm_num [design, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]

example : (![2, (3 : ℝ) + 0, (6 : ℝ) - 0] : Fin 3 → ℝ) = ![2, 3, 6] ∧
    design.mulVec ![2, (3 : ℝ) + 0, (6 : ℝ) - 0] = design.mulVec ![2, 3, 6] := by
  simp

end DomainsTest.Biology.IdenticalConditionBatch
