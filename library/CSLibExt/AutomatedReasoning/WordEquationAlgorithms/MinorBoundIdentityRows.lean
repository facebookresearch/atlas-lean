/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/LinearAlgebra/Matrix/Determinant/TotallyUnimodular.lean` (Mathlib):
Copyright (c) 2024 Martin Dvorak. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Martin Dvorak, Vladimir Kolmogorov, Ivan Sergeev, Bhavik Mehta
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Appending identity rows preserves an absolute minor bound

Let $A$ be an integer $m \times r$ matrix and $M \ge 1$ a real number such that every square
submatrix of $A$ has a determinant of absolute value at most $M$. Then every square submatrix of
the $(m + r) \times r$ matrix obtained by stacking the identity matrix $I_r$ below $A$ has a
determinant of absolute value at most $M$ (`abs_det_submatrix_append_one_le`).

A square submatrix selects equally many distinct rows and columns, in their original order: here
the selections are strictly increasing maps `Fin k → Fin m` (or `Fin (m + r)`) and
`Fin k → Fin r`, and the empty selection has determinant $1$. The stacked matrix is
`Matrix.of (Fin.append A 1)`, whose rows $0, \dots, m - 1$ are the rows of $A$ and whose rows
$m, \dots, m + r - 1$ are the rows of $I_r$.

## Implementation notes

In the source's setting $r \ge 1$ is the number of variables; the statement holds for every $r$,
so the theorem does not assume $r \ge 1$.

## References

The statement is the ATLAS roadmap page *Appending identity rows preserves an absolute minor
bound*, after the source's remark, in the proof of Lemma 36 after Claim 5, that since the
inequality matrix of its system is an identity matrix it is enough to bound the determinants of
the square submatrices of the equality matrix. The proof is derived here, adapted from Mathlib's
proof of `Matrix.IsTotallyUnimodular.fromRows_unitlike`.

* [A. Jeż, *Recompression: a simple and powerful technique for word equations*, arXiv:1203.3705v3
  (2014)][jez2014recompressionv3], §8, proof of Lemma 36, the remark after Claim 5, p. 34;
  published in Journal of the ACM 63(1) (2016), 4:1–4:51 (not read; unverified).
-/

public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.MinimalSolutions

/-- **Appending identity rows preserves an absolute minor bound.** Let $A$ be an integer
$m \times r$ matrix and $M \ge 1$ a real number such that every square submatrix of $A$, given by
strictly increasing selections `f : Fin k → Fin m` of rows and `g : Fin k → Fin r` of columns
(the empty selection included, with determinant $1$), has a determinant of absolute value at most
$M$. Then every square submatrix, given in the same way by strictly increasing selections
`f : Fin k → Fin (m + r)` and `g : Fin k → Fin r`, of the $(m + r) \times r$ matrix
`Matrix.of (Fin.append A 1)` obtained by stacking the identity matrix $I_r$ below $A$ has a
determinant of absolute value at most $M$.

Source: the ATLAS roadmap page *Appending identity rows preserves an absolute minor bound*, after
[A. Jeż, *Recompression: a simple and powerful technique for word equations* (§8, proof of
Lemma 36, the remark after Claim 5, p. 34)][jez2014recompressionv3]; published in Journal of the
ACM 63(1) (2016) (not read; unverified). The proof is derived here, adapted from Mathlib's
`Matrix.IsTotallyUnimodular.fromRows_unitlike`. -/
theorem abs_det_submatrix_append_one_le {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℤ) {M : ℝ}
    (hM : 1 ≤ M)
    (hA : ∀ (k : ℕ) (f : Fin k → Fin m) (g : Fin k → Fin r), StrictMono f → StrictMono g →
      |((A.submatrix f g).det : ℝ)| ≤ M)
    (k : ℕ) (f : Fin k → Fin (m + r)) (g : Fin k → Fin r) (hf : StrictMono f)
    (hg : StrictMono g) :
    |(((Matrix.of (Fin.append A (1 : Matrix (Fin r) (Fin r) ℤ))).submatrix f g).det : ℝ)| ≤
      M := by
  -- Induction on the size `k` of the submatrix, as in Mathlib's
  -- `Matrix.IsTotallyUnimodular.fromRows_unitlike`. If every selected row is a row of `A`, the
  -- assumption on `A` applies. Otherwise some selected row is a row `e_j` of the identity: if the
  -- column `j` is not selected, that row of the submatrix is zero and so is the determinant; if it
  -- is selected, at position `x`, the Laplace expansion along that row gives, up to sign, the minor
  -- without that row and column `x`, a square submatrix of size `k - 1` of the stacked matrix.
  induction k with
  | zero => simpa [Matrix.det_isEmpty] using hM
  | succ k ih =>
    by_cases hall : ∀ i, (f i : ℕ) < m
    · -- Every selected row is a row of `A`.
      let f' : Fin (k + 1) → Fin m := fun i => ⟨f i, hall i⟩
      have hf' : StrictMono f' := fun a b hab => by
        change (f a : ℕ) < f b
        exact hf hab
      have heq : (Matrix.of (Fin.append A (1 : Matrix (Fin r) (Fin r) ℤ))).submatrix f g =
          A.submatrix f' g := by
        ext i j
        have hfi : f i = Fin.castAdd r (f' i) := Fin.ext rfl
        rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.of_apply, hfi]
        exact congrFun (Fin.append_left A (1 : Matrix (Fin r) (Fin r) ℤ) (f' i)) (g j)
      rw [heq]
      exact hA _ f' g hf' hg
    · -- Some selected row is a row `e_j` of the identity.
      obtain ⟨i, hi⟩ := not_forall.mp hall
      have hlt : (f i : ℕ) - m < r := by omega
      set j : Fin r := ⟨(f i : ℕ) - m, hlt⟩ with hj
      have hfi : f i = Fin.natAdd m j := Fin.ext (by simp only [Fin.val_natAdd, hj]; omega)
      have hrow : ∀ y, (Matrix.of (Fin.append A (1 : Matrix (Fin r) (Fin r) ℤ))).submatrix f g i y =
          if g y = j then 1 else 0 := by
        intro y
        rw [Matrix.submatrix_apply, Matrix.of_apply, hfi,
          congrFun (Fin.append_right A (1 : Matrix (Fin r) (Fin r) ℤ) j) (g y), Matrix.one_apply]
        by_cases h : g y = j
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h.symm)]
        · have h' : j ≠ g y := fun e => h e.symm
          rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]
      by_cases hx : ∃ x, g x = j
      · obtain ⟨x, hx⟩ := hx
        have key : ((Matrix.of (Fin.append A (1 : Matrix (Fin r) (Fin r) ℤ))).submatrix f g).det =
            (-1) ^ ((i : ℕ) + (x : ℕ)) *
              ((Matrix.of (Fin.append A (1 : Matrix (Fin r) (Fin r) ℤ))).submatrix
                (f ∘ i.succAbove) (g ∘ x.succAbove)).det := by
          rw [Matrix.det_succ_row _ i, Fintype.sum_eq_single x]
          · rw [hrow, ite_eq_left_of_eq_true _ _ (eq_true hx), mul_one, Matrix.submatrix_submatrix]
          · intro y hy
            have hne : g y ≠ j := fun h => hy (hg.injective (h.trans hx.symm))
            rw [hrow, ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero, zero_mul]
        rw [key, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow, abs_neg,
          abs_one, one_pow, one_mul]
        exact ih (f ∘ i.succAbove) (g ∘ x.succAbove) (hf.comp (Fin.strictMono_succAbove i))
          (hg.comp (Fin.strictMono_succAbove x))
      · have key : ((Matrix.of (Fin.append A (1 : Matrix (Fin r) (Fin r) ℤ))).submatrix f g).det =
            0 := by
          rw [Matrix.det_succ_row _ i]
          refine Finset.sum_eq_zero fun y _ => ?_
          have hne : g y ≠ j := fun h => hx ⟨y, h⟩
          rw [hrow, ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero, zero_mul]
        rw [key, Int.cast_zero, abs_zero]
        exact le_trans zero_le_one hM

end Cslib.AutomatedReasoning.MinimalSolutions
