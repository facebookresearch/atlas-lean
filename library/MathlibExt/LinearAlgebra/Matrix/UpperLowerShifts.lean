/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Fin

/-!
# Upper and lower shifts over a ring

Write `X` for the lower shift and `Z` for the upper shift. A matrix unit multiplied on the right by
`X` moves one place to the left; in the first column it becomes zero. Multiplied on the left by `Z`
it moves one place up; in the first row it becomes zero. We use these rules to compute `Z * X` and
to read diagonal entries in reverse order.
-/

namespace Matrix

variable {R : Type*} [Ring R] {n : ℕ}

/- At column `i.succ`, exactly the shift unit with row `i.succ` contributes. -/
private theorem single_mul_lowerShift (a : Fin (n + 1)) (i : Fin n) :
    single a i.succ (1 : R) * (∑ j : Fin n, single j.succ j.castSucc 1) =
      single a i.castSucc 1 := by
  rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ h
    exact single_mul_single_of_ne _ _ _ _ ((Fin.succ_injective n).ne h.symm) _

/- At row `i.succ`, exactly the shift unit with column `i.succ` contributes. -/
private theorem upperShift_mul_single (i : Fin n) (b : Fin (n + 1)) :
    (∑ j : Fin n, single j.castSucc j.succ (1 : R)) * single i.succ b 1 =
      single i.castSucc b 1 := by
  rw [Matrix.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ h
    exact single_mul_single_of_ne _ _ _ _ ((Fin.succ_injective n).ne h) _

/-- **Product of the upper and lower shifts.** Over any ring with identity, let $X$ and $Z$ be
the square matrices with ones immediately below and immediately above the diagonal, respectively,
and zeros elsewhere. Then $ZX$ equals the identity minus the last diagonal matrix unit.
The size is $n+1$, so this includes size one, when both sums are empty.

See also Zachary Mesyan, Commutator rings, Bulletin of the Australian Mathematical Society 74
(2006), no. 2, 279–288 (not read; unverified). This formalization makes no claim of independence
or priority. -/
public theorem upperShift_mul_lowerShift (R : Type*) [Ring R] (n : ℕ) :
    let X := ∑ i : Fin n, single i.succ i.castSucc (1 : R)
    let Z := ∑ i : Fin n, single i.castSucc i.succ (1 : R)
    Z * X = 1 - single (Fin.last n) (Fin.last n) (1 : R) := by
  dsimp only
  rw [Matrix.sum_mul, eq_sub_iff_add_eq]
  simp_rw [single_mul_lowerShift]
  exact (Fin.sum_univ_castSucc fun i : Fin (n + 1) => single i i (1 : R)).symm.trans sum_single_one

/-- **Last diagonal entry of a shifted matrix.** Let $A$ be a square matrix of size $n+1$ over a
ring with identity. Let $X$ and $Z$ have ones immediately below and immediately above the diagonal,
respectively, and zeros elsewhere. Write $Y$ for the last diagonal matrix unit. For $0 ≤ l ≤ n$,
$YX^l A Z^l Y$ has only one possibly nonzero entry: the last diagonal entry, equal to the entry
of $A$ that is $l$ places back from the end of the diagonal. With indices starting at zero its
index is $n-l$.

See also Zachary Mesyan, Commutator rings, Bulletin of the Australian Mathematical Society 74
(2006), no. 2, 279–288 (not read; unverified). This formalization makes no claim of independence
or priority. -/
public theorem last_single_mul_shift_pow (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (l : Fin (n + 1)) :
    let X := ∑ i : Fin n, single i.succ i.castSucc (1 : R)
    let Z := ∑ i : Fin n, single i.castSucc i.succ (1 : R)
    let Y := single (Fin.last n) (Fin.last n) (1 : R)
    Y * X ^ l.val * A * Z ^ l.val * Y = single (Fin.last n) (Fin.last n) (A l.rev l.rev) := by
  intro X Z Y
  have shift (i : Fin (n + 1)) :
      Y * X ^ i.val = single (Fin.last n) i.rev (1 : R) ∧
      Z ^ i.val * Y = single i.rev (Fin.last n) (1 : R) := by
    induction i using Fin.induction with
    | zero => simp [Y]
    | succ i ih =>
      rw [Fin.rev_castSucc, Fin.val_castSucc] at ih
      rw [Fin.rev_succ, Fin.val_succ, pow_succ, pow_succ' Z, ← mul_assoc, mul_assoc Z, ih.1, ih.2]
      exact ⟨single_mul_lowerShift _ _, upperShift_mul_single _ _⟩
  rw [mul_assoc _ (Z ^ _) Y, (shift l).1, (shift l).2, single_mul_mul_single, one_mul, mul_one]

end Matrix
