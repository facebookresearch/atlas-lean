/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.RandomDisjunctMatrix

/-!
# Exact and bounded failure probabilities for two columns

With two fair rows, both ordered singleton patterns must occur, in either order, among the
sixteen equally weighted matrices. With four rows of mutually independent entries of bias
$1/3$, the union bound drops below one.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace RandomDisjunctMatrixTest

open MathlibExt.Combinatorics.Coding.RandomDisjunctMatrix MathlibExt.Combinatorics.Coding Finset

set_option synthInstance.maxSize 2048 in
private instance (M : Fin 2 → Fin 2 → Bool) :
    Decidable (DisjunctColumns.IsDisjunct (fun j ↦ univ.filter (fun i ↦ M i j = true)) 1) := by
  unfold DisjunctColumns.IsDisjunct
  infer_instance

/-- **Exact two-column failure probability.**
With two rows, two columns, bias $1/2$ and competitor budget one, fourteen of sixteen matrices
fail. The failure probability is $7/8$; this value is computed here. -/
theorem fair_failure : failure (1 / 2) 2 1 2 = 7 / 8 := by
  have hc : #{M : Fin 2 → Fin 2 → Bool |
      ¬DisjunctColumns.IsDisjunct (fun j ↦ univ.filter (fun i ↦ M i j = true)) 1} = 14 := by
    decide +kernel
  have hr (r : Fin 2 → Bool) : rowWeight (1 / 2) r = 1 / 4 := by
    simp [rowWeight, MathlibExt.Probability.Statistics.BernoulliMLE.bernoulliLikelihood,
      Fin.prod_univ_two]
    split <;> split <;> norm_num
  unfold MathlibExt.Combinatorics.Coding.RandomDisjunctMatrix.failure
  rw [filter_congr_decidable univ (fun M : Fin 2 → Fin 2 → Bool ↦
    ¬DisjunctColumns.IsDisjunct (fun j ↦ univ.filter (fun i ↦ M i j = true)) 1) _]
  simp only [hr, prod_const, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul, hc]
  norm_num

-- For two independent bits of bias 1/3, a row isolates one specified target from the other column
-- with mass 2/9.
example : ∑ r ∈ univ.filter (fun r : Fin 2 → Bool ↦ r 0 = true ∧ ∀ k ∈ ({1} : Finset _),
    r k = false), rowWeight (1 / 3) r = 2 / 9 := by
  rw [isolation_mass (1 / 3) 0 {1} (by decide)]
  norm_num

example : failure (1 / 3) 2 1 4 ≤ 4802 / 6561 := by
  refine (failure_le (by decide : 1 < 2) (p := 1 / 3) (by constructor <;> norm_num) 4).trans_eq ?_
  norm_num

end RandomDisjunctMatrixTest
