/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LinearProgrammingSmallWitness
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.Convex.LPBasic

-- Two opposite inequalities force an exact tie. Rounding the two coordinates independently
-- need not preserve feasibility; the scaled witness must have equal, positive entries.
example : ∃ q : Bool → ℕ, 0 < q true ∧ q false = q true ∧ ∀ s, (q s).size ≤ 29 := by
  let a := fun r s : Bool => if r = s then (1 : ℤ) else -1
  have ha (r s) : |(a r s : ℝ)| ≤ 2 ^ 0 := by
    unfold a
    split <;> norm_num
  obtain ⟨q, hq, hr, hb⟩ := exists_small_nat_weights a 0 ha (fun _ => 1 / 2)
    (by intro; norm_num) (by norm_num) (by intro r; cases r <;> norm_num [a])
  have h₁ := hr true
  have h₂ := hr false
  simp [a] at h₁ h₂
  have e : q false = q true := le_antisymm h₁ h₂
  simp [e] at hq
  exact ⟨q, by omega, e, by simpa using hb⟩

-- With no inequality rows there must still be a nonzero weight.
example : ∃ q : Unit → ℕ, 0 < q () ∧ (q ()).size ≤ 3 := by
  obtain ⟨q, hq, _, hb⟩ := exists_small_nat_weights (fun r : Fin 0 => fun _ : Unit => r.elim0)
    0 (fun r => r.elim0) (fun _ => 1) (by intro; exact zero_le_one) (by simp) (fun r => r.elim0)
  exact ⟨q, by simpa using hq, by simpa using hb ()⟩
