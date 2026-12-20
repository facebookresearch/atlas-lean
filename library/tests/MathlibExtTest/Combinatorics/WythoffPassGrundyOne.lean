/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WythoffPassGrundyOne
import Mathlib.Data.Fintype.Basic

namespace MetaMathlibExt.WythoffPassGrundyOneTest

-- Expected values tabulated by taking the mex of predecessors in row-major order.
-- Row `x`, column `y`; classical table first, then the table with the pass available.
private def classicalGrid : Array (Array ℕ) := #[
    #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
    #[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12],
    #[2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13],
    #[3, 4, 5, 6, 2, 0, 1, 9, 10, 12, 8, 7, 15, 11, 16],
    #[4, 5, 3, 2, 7, 6, 9, 0, 1, 8, 13, 12, 11, 16, 15],
    #[5, 3, 4, 0, 6, 8, 10, 1, 2, 7, 12, 14, 9, 15, 17],
    #[6, 7, 8, 1, 9, 10, 3, 4, 5, 13, 0, 2, 16, 17, 18],
    #[7, 8, 6, 9, 0, 1, 4, 5, 3, 14, 15, 13, 17, 2, 10],
    #[8, 6, 7, 10, 1, 2, 5, 3, 4, 15, 16, 17, 18, 0, 9],
    #[9, 10, 11, 12, 8, 7, 13, 14, 15, 16, 17, 6, 19, 5, 1]]

private def passGrid : Array (Array ℕ) := #[
    #[0, 2, 1, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13],
    #[2, 1, 3, 0, 6, 4, 8, 7, 5, 9, 12, 10, 14, 13, 11],
    #[1, 3, 2, 6, 4, 0, 7, 5, 8, 12, 10, 9, 13, 11, 14],
    #[4, 0, 6, 3, 1, 2, 9, 10, 11, 13, 7, 5, 8, 12, 15],
    #[3, 6, 4, 1, 5, 7, 10, 2, 0, 14, 11, 13, 12, 15, 8],
    #[6, 4, 0, 2, 7, 9, 11, 3, 1, 5, 13, 15, 10, 8, 16],
    #[5, 8, 7, 9, 10, 11, 4, 0, 6, 3, 1, 16, 2, 18, 17],
    #[8, 7, 5, 10, 2, 3, 0, 6, 4, 11, 14, 17, 1, 9, 19],
    #[7, 5, 8, 11, 0, 1, 6, 4, 10, 16, 15, 18, 9, 2, 3],
    #[10, 9, 12, 13, 14, 5, 3, 11, 16, 7, 8, 19, 15, 6, 0]]

private def expected (x y : ℕ) (p : Bool) : ℕ :=
  ((if p then passGrid else classicalGrid)[x]?.getD #[])[y]?.getD 0

private def avoids (x y : ℕ) (p : Bool) (m : ℕ) : Prop :=
  (∀ u < x, expected u y p ≠ m) ∧ (∀ v < y, expected x v p ≠ m) ∧
    (∀ t < min x y + 1, 1 ≤ t → expected (x - t) (y - t) p ≠ m) ∧
    (p = true → 0 < x + y → expected x y false ≠ m)

private instance (x y : ℕ) (p : Bool) (m : ℕ) : Decidable (avoids x y p m) := by
  unfold avoids
  infer_instance

private theorem grid_certificate : ∀ (p : Bool) (x : Fin 10) (y : Fin 15),
    avoids x y p (expected x y p) ∧ ∀ m < expected x y p, ¬ avoids x y p m := by
  decide +kernel

-- Transport the numerical certificate through the public mex equation, not through the
-- implementation of the Grundy function or the new equivalence.
private theorem grid_correct (x y : ℕ) (p : Bool) (hx : x < 10) (hy : y < 15) :
    wythoffExtraMoveGrundy true x y p = expected x y p := by
  obtain ⟨hmiss, hlt⟩ := grid_certificate p ⟨x, hx⟩ ⟨y, hy⟩
  rw [wythoffExtraMoveGrundy_eq]
  trans sInf {m | avoids x y p m}
  · congr 1
    ext m
    simp only [Set.mem_ofPred_eq, avoids, Bool.true_eq_false, false_or]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
    · exact forall_congr' fun u => imp_congr_right fun hu => by
        rw [grid_correct u y p (by omega) hy]
    · exact forall_congr' fun v => imp_congr_right fun hv => by
        rw [grid_correct x v p hx (by omega)]
    · refine forall_congr' fun t => ?_
      have ht : t < min x y + 1 ↔ t ≤ x ∧ t ≤ y := by
        rw [Nat.lt_succ_iff, le_min_iff]
      rw [ht, and_imp]
      constructor
      · intro h htx hty ht₁
        rw [← grid_correct (x - t) (y - t) p (by omega) (by omega)]
        exact h ht₁ htx hty
      · intro h ht₁ htx hty
        rw [grid_correct (x - t) (y - t) p (by omega) (by omega)]
        exact h htx hty ht₁
    · refine imp_congr_right fun hp => imp_congr_right fun _ => ?_
      rw [grid_correct x y false hx hy]
  · exact le_antisymm (Nat.sInf_le hmiss) (le_csInf ⟨_, hmiss⟩ fun m hm =>
      le_of_not_gt fun h => hlt m h hm)
termination_by 2 * (x + y) + p.toNat
decreasing_by
  all_goals first | omega | (simp [hp])

-- At (9, 14) both sides hold, independently of the theorem.
example : wythoffExtraMoveGrundy true 9 14 true = 0 ∧
    wythoffExtraMoveGrundy true 9 14 false = 1 :=
  ⟨grid_correct 9 14 true (by decide) (by decide),
    grid_correct 9 14 false (by decide) (by decide)⟩

-- At (9, 9) neither side holds and the full Grundy values are different.
example : wythoffExtraMoveGrundy true 9 9 true = 7 ∧
    wythoffExtraMoveGrundy true 9 9 false = 16 :=
  ⟨grid_correct 9 9 true (by decide) (by decide), grid_correct 9 9 false (by decide) (by decide)⟩

-- The terminal position shows why the size restriction cannot be dropped.
example : wythoffExtraMoveGrundy true 0 0 true = 0 ∧
    wythoffExtraMoveGrundy true 0 0 false = 0 :=
  ⟨grid_correct 0 0 true (by decide) (by decide), grid_correct 0 0 false (by decide) (by decide)⟩

example : wythoffPassGrundy 9 14 true = 0 ↔ wythoffPassGrundy 9 14 false = 1 :=
  wythoffPassGrundy_true_eq_zero_iff 9 14 (Or.inl (by decide))

end MetaMathlibExt.WythoffPassGrundyOneTest
