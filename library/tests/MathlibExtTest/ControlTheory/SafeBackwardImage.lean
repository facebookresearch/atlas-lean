/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.SafeBackwardImage
import Mathlib.Tactic.Linarith

/-!
# Tests for the safe backward image of a backup-invariant set

An integer example: the step map is $F(x, u) = x + u$, the backup law steps down by one while the
state is positive, the constraint set is $\{x \le 5\}$ and the backup set is $\{x \le 0\}$. Over
the horizon $N = 3$, the state $3$ lies in the safe backward image and the state $4$ does not, and
every closed-loop trajectory of the filter that starts at $0$ stays at most $5$, whatever the
desired inputs.
-/

namespace MathlibExtTest.ControlTheory.SafeBackwardImage

open _root_.ControlTheory

/-- The backup law of the example: step down by one while the state is positive. -/
def ub (x : ℤ) : ℤ := if 0 < x then -1 else 0

-- The state `3` lies in the safe backward image over the horizon `3`.
example : (∀ i < 3, (fun y : ℤ => y + ub y)^[i] 3 ≤ 5) ∧ (fun y : ℤ => y + ub y)^[3] 3 ≤ 0 := by
  decide

-- The state `4` does not: three backup steps end at `1`.
example : ¬ ((fun y : ℤ => y + ub y)^[3] 4 ≤ 0) := by
  decide

-- The backup set `{x ≤ 0}` lies in the safe backward image.
example (x : ℤ) (hx : x ≤ 0) :
    (∀ i < 3, (fun y : ℤ => y + ub y)^[i] x ≤ 5) ∧ (fun y : ℤ => y + ub y)^[3] x ≤ 0 :=
  (safeBackwardImage_backupInvariant (fun x u : ℤ => x + u) ub {x | x ≤ 5} {x | x ≤ 0} 3
    (fun x (hx : x ≤ 0) => show x ≤ 5 by linarith)
    (fun x (hx : x ≤ 0) => show x + ub x ≤ 0 by simp [ub, not_lt.mpr hx, hx]) (by norm_num)).1.1
    hx

-- Every trajectory of the filter that starts at `0` stays at most `5`, whatever the desired
-- inputs `u`.
example (u : ℕ → ℤ) (x : ℕ → ℤ) (hx0 : x 0 = 0)
    (hfilter : ∀ k,
      ((∀ i < 3, (fun y : ℤ => y + ub y)^[i] (x k + u k) ≤ 5) ∧
          (fun y : ℤ => y + ub y)^[3] (x k + u k) ≤ 0) ∧ x (k + 1) = x k + u k ∨
      ¬ ((∀ i < 3, (fun y : ℤ => y + ub y)^[i] (x k + u k) ≤ 5) ∧
          (fun y : ℤ => y + ub y)^[3] (x k + u k) ≤ 0) ∧ x (k + 1) = x k + ub (x k))
    (k : ℕ) : x k ≤ 5 := by
  have h := (safeBackwardImage_backupInvariant (fun x u : ℤ => x + u) ub {x | x ≤ 5} {x | x ≤ 0} 3
    (fun x (hx : x ≤ 0) => show x ≤ 5 by linarith)
    (fun x (hx : x ≤ 0) => show x + ub x ≤ 0 by simp [ub, not_lt.mpr hx, hx]) (by norm_num)).2.2
    u x (by rw [hx0]; decide) hfilter k
  exact h.2

end MathlibExtTest.ControlTheory.SafeBackwardImage
