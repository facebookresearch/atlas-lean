/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic

/-!
# Narayana numbers.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Narayana number.** For positive integers $n$ and $k$, the Narayana number $N(n, k)$ is the
natural number $\lfloor \binom{n}{k}\binom{n}{k-1} / n \rfloor$.

Source: concept `jis_sem_6a8b07ab7f79ed673976aec8`; source statements
`jis_5e63e8dec0bd7e8127ff4261` and `jis_6939ec31631161285ec502bd`. -/
def narayana (n k : {n : ℕ // 0 < n}) : ℕ :=
  (Nat.choose n.val k.val * Nat.choose n.val (k.val - 1)) / n.val

/-- **Defining formula for the Narayana number.** For positive integers $n$ and $k$, the Narayana
number $N(n, k)$ satisfies $N(n, k) = \lfloor \binom{n}{k}\binom{n}{k-1} / n \rfloor$.

Source: concept `jis_sem_6a8b07ab7f79ed673976aec8`; source statements
`jis_5e63e8dec0bd7e8127ff4261` and `jis_6939ec31631161285ec502bd`. -/
theorem narayana_eq (n k : {n : ℕ // 0 < n}) :
    narayana n k
      = (Nat.choose n.val k.val * Nat.choose n.val (k.val - 1)) / n.val :=
  rfl

/-- **Second formula for the Narayana number.** For positive integers $n$ and $k$, the Narayana
number $N(n, k)$ satisfies $N(n, k) = \lfloor \binom{n-1}{k-1}\binom{n}{k-1} / k \rfloor$.

Source: concept `jis_sem_6a8b07ab7f79ed673976aec8`; source statements
`jis_5e63e8dec0bd7e8127ff4261` and `jis_6939ec31631161285ec502bd`. -/
theorem narayana_eq_second (n k : {n : ℕ // 0 < n}) :
    narayana n k
      = (Nat.choose (n.val - 1) (k.val - 1) * Nat.choose n.val (k.val - 1))
        / k.val := by
  unfold narayana
  obtain ⟨m, hm⟩ : ∃ m, n.val = m + 1 := Nat.exists_eq_add_of_le' n.property
  obtain ⟨j, hj⟩ : ∃ j, k.val = j + 1 := Nat.exists_eq_add_of_le' k.property
  rw [hm, hj]
  simp only [Nat.add_sub_cancel]
  rw [← Nat.mul_div_mul_right _ _ (Nat.succ_pos j)]
  rw [Nat.mul_right_comm, ← Nat.add_one_mul_choose_eq, Nat.mul_assoc]
  exact Nat.mul_div_mul_left _ _ (Nat.succ_pos m)

end

end MetaMathlibExt
