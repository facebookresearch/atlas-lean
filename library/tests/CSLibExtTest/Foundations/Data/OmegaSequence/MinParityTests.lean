/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Data.OmegaSequence.MinParity

/-!
# Tests for the min-parity condition and reversed priorities

* `1, 3, 2, 3, 2, 3, ...` (bounded by `3`): the least value occurring infinitely often is `2`, so
  the even min-parity condition holds, although the least entry `1` and the largest value `3`
  occurring infinitely often are odd. With `D = 4` the reversed sequence `3, 1, 2, 1, 2, 1, ...`
  satisfies `ParityEven`.
* `1, 2, 1, 2, ...` (bounded by `2`): the least value occurring infinitely often is `1`, so the
  even min-parity condition fails, and with `D = 2` the reversed sequence `1, 0, 1, 0, ...` does
  not satisfy `ParityEven`, although the sequence itself does.
* For bounded sequences, `∃ n, Even n ∧ IsLeast (infOcc ps) n` says that the least value occurring
  infinitely often, which exists, is even.
* The hypotheses are needed: for the constant sequence `1` with `D = 0`, which breaks
  `ps k ≤ D`, and for the constant sequence `0` with the odd `D = 1`, the two conditions differ.
-/

@[expose] public section

namespace Cslib.ωSequence.MinParityTests

open Filter

/-- `1` at index `0`, then `3, 2, 3, 2, ...`: `3` at odd indices and `2` at positive even
indices. -/
def oneThenThreeTwo : ωSequence ℕ := fun k => if k = 0 then 1 else 2 + k % 2

theorem oneThenThreeTwo_le (k : ℕ) : oneThenThreeTwo k ≤ 3 := by
  change (if k = 0 then 1 else 2 + k % 2) ≤ 3
  split_ifs <;> omega

theorem frequently_oneThenThreeTwo_iff (m : ℕ) :
    (∃ᶠ k in atTop, oneThenThreeTwo k = m) ↔ m = 2 ∨ m = 3 := by
  constructor
  · intro h
    obtain ⟨k, hk, hkm⟩ := frequently_atTop.mp h 1
    change (if k = 0 then 1 else 2 + k % 2) = m at hkm
    split_ifs at hkm <;> omega
  · rintro (rfl | rfl) <;> rw [frequently_atTop] <;> intro a
    · exact ⟨2 * a + 2, by omega, by
        change (if 2 * a + 2 = 0 then 1 else 2 + (2 * a + 2) % 2) = 2
        rw [ite_eq_right (by omega)]
        omega⟩
    · exact ⟨2 * a + 1, by omega, by
        change (if 2 * a + 1 = 0 then 1 else 2 + (2 * a + 1) % 2) = 3
        rw [ite_eq_right (by omega)]
        omega⟩

/-- The even min-parity condition holds: `2` is the least value occurring infinitely often. -/
theorem oneThenThreeTwo_minParity : ∃ n, Even n ∧ IsLeast (infOcc oneThenThreeTwo) n :=
  ⟨2, even_two, (frequently_oneThenThreeTwo_iff 2).mpr (Or.inl rfl), fun m hm => by
    rcases (frequently_oneThenThreeTwo_iff m).mp hm with rfl | rfl <;> omega⟩

/-- The sequence itself satisfies the odd max-parity condition: `3` is the largest value occurring
infinitely often. -/
example : ParityOdd oneThenThreeTwo :=
  ⟨3, ⟨1, rfl⟩, (frequently_oneThenThreeTwo_iff 3).mpr (Or.inr rfl), fun m hm => by
    rcases (frequently_oneThenThreeTwo_iff m).mp hm with rfl | rfl <;> omega⟩

/-- With `d = 3` and `D = 4`, the reversed sequence `3, 1, 2, 1, 2, 1, ...` satisfies the even
max-parity condition. -/
example : ParityEven (oneThenThreeTwo.map (4 - ·)) :=
  (exists_even_isLeast_infOcc_iff_parityEven_map_const_sub oneThenThreeTwo_le (by omega)
    (by decide)).mp oneThenThreeTwo_minParity

/-- `1, 2, 1, 2, ...`. -/
def oneTwo : ωSequence ℕ := fun k => k % 2 + 1

theorem oneTwo_le (k : ℕ) : oneTwo k ≤ 2 := by
  change k % 2 + 1 ≤ 2
  omega

theorem frequently_oneTwo_iff (m : ℕ) : (∃ᶠ k in atTop, oneTwo k = m) ↔ m = 1 ∨ m = 2 := by
  constructor
  · intro h
    obtain ⟨k, hkm⟩ := h.exists
    change k % 2 + 1 = m at hkm
    omega
  · rintro (rfl | rfl) <;> rw [frequently_atTop] <;> intro a
    · exact ⟨2 * a, by omega, by change (2 * a) % 2 + 1 = 1; omega⟩
    · exact ⟨2 * a + 1, by omega, by change (2 * a + 1) % 2 + 1 = 2; omega⟩

/-- The even min-parity condition fails: `1` is the least value occurring infinitely often. -/
theorem oneTwo_not_minParity : ¬ ∃ n, Even n ∧ IsLeast (infOcc oneTwo) n := by
  rintro ⟨n, hn, hmem, hlow⟩
  have h1 : n ≤ 1 := hlow ((frequently_oneTwo_iff 1).mpr (Or.inl rfl))
  rcases (frequently_oneTwo_iff n).mp hmem with rfl | rfl
  · exact absurd hn (by decide)
  · omega

/-- The sequence itself satisfies the even max-parity condition. -/
example : ParityEven oneTwo :=
  ⟨2, even_two, (frequently_oneTwo_iff 2).mpr (Or.inr rfl), fun m hm => by
    rcases (frequently_oneTwo_iff m).mp hm with rfl | rfl <;> omega⟩

/-- With `d = D = 2`, the reversed sequence `1, 0, 1, 0, ...` does not satisfy the even
max-parity condition. -/
example : ¬ ParityEven (oneTwo.map (2 - ·)) := fun h =>
  oneTwo_not_minParity
    ((exists_even_isLeast_infOcc_iff_parityEven_map_const_sub oneTwo_le le_rfl even_two).mpr h)

/-- For bounded sequences, the even min-parity condition says that the least value occurring
infinitely often is even. -/
example {ps : ωSequence ℕ} {d : ℕ} (hb : ∀ k, ps k ≤ d) :
    (∃ n, Even n ∧ IsLeast (infOcc ps) n) ↔ ∀ n, IsLeast (infOcc ps) n → Even n := by
  obtain ⟨n₀, -, h₀⟩ := exists_isLeast_infOcc hb
  constructor
  · rintro ⟨n, hn, hl⟩ m hm
    rwa [hm.unique hl]
  · exact fun h => ⟨n₀, h n₀ h₀, h₀⟩

theorem infOcc_const (c : ℕ) : infOcc (const c) = {c} := by
  ext m
  simp only [infOcc, Set.mem_ofPred_eq, get_const, frequently_const, Set.mem_singleton_iff]
  exact eq_comm

theorem minParity_const_iff (c : ℕ) :
    (∃ n, Even n ∧ IsLeast (infOcc (const c)) n) ↔ Even c := by
  rw [infOcc_const]
  exact ⟨fun ⟨n, hn, hl⟩ => hl.unique isLeast_singleton ▸ hn, fun h => ⟨c, h, isLeast_singleton⟩⟩

theorem parityEven_const_iff (c : ℕ) : ParityEven (const c) ↔ Even c := by
  simp only [ParityEven, isMaxInfOcc_iff_isGreatest_infOcc, infOcc_const]
  exact ⟨fun ⟨n, hn, hg⟩ => hg.unique isGreatest_singleton ▸ hn,
    fun h => ⟨c, h, isGreatest_singleton⟩⟩

/-- Without `ps k ≤ D` the equivalence fails: the constant sequence `1` does not satisfy the even
min-parity condition, but with `D = 0` its reversal is the constant sequence `0 - 1 = 0`, which
satisfies the even max-parity condition. -/
example :
    ¬ ((∃ n, Even n ∧ IsLeast (infOcc (const 1)) n) ↔ ParityEven ((const 1).map (0 - ·))) := by
  rw [map_const, minParity_const_iff, parityEven_const_iff]
  decide

/-- Without `Even D` the equivalence fails: the constant sequence `0` satisfies the even
min-parity condition, but with `D = 1` its reversal `1, 1, ...` does not satisfy the even
max-parity condition. -/
example :
    ¬ ((∃ n, Even n ∧ IsLeast (infOcc (const 0)) n) ↔ ParityEven ((const 0).map (1 - ·))) := by
  rw [map_const, minParity_const_iff, parityEven_const_iff]
  decide

end Cslib.ωSequence.MinParityTests
