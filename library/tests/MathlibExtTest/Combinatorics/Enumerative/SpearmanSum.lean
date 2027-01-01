/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SpearmanSum
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.NormNum

/-!
# Tests for Spearman's sum and coefficient

A ranking of $3$ items and its reverse have Spearman's sum $8 = 3(3^2 - 1)/3$ and coefficient $-1$.
The places $(2,0,1)$ against $(0,1,2)$ have Spearman's sum $6$ and coefficient $-1/2$. A ranking of
$4$ items and its reverse have Spearman's sum $20$. No example assumes a hypothesis.
-/

@[expose] public section

open MetaMathlibExt

namespace MetaMathlibExt.Test.SpearmanSum

/-- A ranking of $3$ items and its reverse have Spearman's sum $8$. -/
example :
    spearmanSum (1 : Equiv.Perm (Fin 3)) ((1 : Equiv.Perm (Fin 3)).trans Fin.revPerm) = 8 := by
  decide

/-- A ranking of $3$ items and its reverse have Spearman's coefficient $-1$. -/
example : spearmanRho ((1 : Equiv.Perm (Fin 3)).trans Fin.revPerm) 1 = -1 :=
  (spearmanRho_eq_neg_one_iff (by norm_num) _ _).2 fun _ => rfl

/-- The places $(2,0,1)$ against $(0,1,2)$ have Spearman's sum $6$. -/
example : spearmanSum (finRotate 3).symm 1 = 6 := by
  decide

/-- The places $(2,0,1)$ against $(0,1,2)$ have Spearman's coefficient $-1/2$. -/
example : spearmanRho (finRotate 3).symm 1 = -1 / 2 := by
  have h : spearmanSum (finRotate 3).symm 1 = 6 := by decide
  rw [spearmanRho, h]
  norm_num

/-- A ranking of $4$ items and its reverse have Spearman's sum $20$. -/
example :
    spearmanSum (1 : Equiv.Perm (Fin 4)) ((1 : Equiv.Perm (Fin 4)).trans Fin.revPerm) = 20 := by
  decide

end MetaMathlibExt.Test.SpearmanSum
