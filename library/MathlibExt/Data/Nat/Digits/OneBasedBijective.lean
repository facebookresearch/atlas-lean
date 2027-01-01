/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Nat.Digits.OneBased

/-! # Unique representation by one-based digits -/

public section

namespace Nat

/-- For every positive base `N`, every natural number is represented by exactly one
finite string of digits from `1` through `N`, with the least significant digit first.
The letter `i : Fin N` represents `i.val + 1`. The empty string represents zero.
This includes base one.

Source: [J. Schöpf, F. Mitterwallner and A. Middeldorp, *Confluence of Logically Constrained
Rewrite Systems Revisited* (Section 3, proof of Theorem 1, p. 301)][schoepf2024confluence]
(not read; unverified)
-/
theorem ofOneBasedDigits_bijective (N : ℕ+) : Function.Bijective (ofOneBasedDigits N) := by
  rw [Function.bijective_iff_existsUnique]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨[], rfl, ?_⟩
      rintro (_ | ⟨i, w⟩) h
      · rfl
      · simp [← Nat.add_assoc] at h
    | succ n =>
      obtain ⟨w, hw, unique⟩ := ih (n / N.val) (Nat.lt_succ_of_le (Nat.div_le_self n _))
      refine ⟨⟨n % N.val, Nat.mod_lt n N.pos⟩ :: w, ?_, ?_⟩
      · simp only [ofOneBasedDigits_cons, hw, ← Nat.add_assoc, Nat.div_add_mod]
      · rintro (_ | ⟨i, v⟩) h
        · exact (Nat.zero_ne_add_one n h).elim
        rw [ofOneBasedDigits_cons, ← Nat.add_assoc] at h
        have eq := Nat.succ.inj h
        rw [Nat.add_comm] at eq
        obtain ⟨quot, rem⟩ := (Nat.div_mod_unique N.pos).mpr ⟨eq, i.isLt⟩
        exact congrArg₂ List.cons (Fin.ext rem.symm) (unique v quot.symm)

end Nat
