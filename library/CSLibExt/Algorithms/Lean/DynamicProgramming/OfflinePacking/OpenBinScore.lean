/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic

/-!
# Dominance for an open bin

A state records the number of bins already used and the load of its one open bin. For
fixed capacity `C`, feasible loads are in `[0,C]`, so one additional bin costs more in
the numeric encoding than any possible difference of loads. This matters when an item
overflows one candidate's open bin but not another's.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.OfflinePacking.OpenBinScore

-- Only keys with a load at most the capacity are used to compare packings.
/-- **Lexicographic key for the number of bins and the open load.** `key C k u = k * (C + 1) + u`.

Source: defined here (bounded-pair encoding). -/
def key (C k u : ℕ) := k*(C+1)+u

-- Without that bound an extra unit of load can carry into the count: at capacity two, one bin with
-- load three and two bins with load zero have the same key.
/-- **For loads at most the capacity, the numeric key compares bin count first and load second.** If
`u ≤ C` and `v ≤ C`, then `key C k u ≤ key C l v` exactly when `k < l`, or `k = l` and `u ≤ v`.

Source: bounded radix comparison proved here. -/
theorem key_le_iff {C k l u v} (hu : u ≤ C) (hv : v ≤ C) :
    key C k u ≤ key C l v ↔ k < l ∨ k = l ∧ u ≤ v := by
  have strict {i j a b : ℕ} (lt : i < j) (bound : a ≤ C) : key C i a < key C j b := by
    have step := Nat.mul_le_mul_right (C+1) (show i+1 ≤ j from lt)
    rw [Nat.add_mul,Nat.one_mul] at step; unfold key; omega
  constructor
  · intro h; rcases Nat.lt_trichotomy k l with lt|eq|gt
    · exact .inl lt
    · subst l; exact .inr ⟨rfl,by unfold key at h; omega⟩
    · exact ((strict gt hv).not_ge h).elim
  · rintro (lt|⟨rfl,le⟩)
    · exact Nat.le_of_lt (strict lt hu)
    · exact Nat.add_le_add_left le _

-- Use the current bin when possible, or start a new one; the empty state opens a bin even for an
-- item of size zero.
/-- **Add one item to an open-bin state.** `next C a k u` is `(k + 1, a)` if `k = 0` or `C < u + a`,
and `(k, u + a)` otherwise.

Source: defined here (local extension used by the exact subset recurrence). -/
def next (C a k u : ℕ) : ℕ × ℕ :=
  if k = 0 ∨ C < u+a then (k+1,a) else (k,u+a)

-- A state with fewer bins may have to open a new one, but then its fresh load is no larger than
-- that of a competing state which stayed in its existing bin.
/-- **Keeping just the best key cannot spoil a subsequent extension.** If `a ≤ C`, `u ≤ C`, `v ≤ C`
and `key C k u ≤ key C l v`, then the key of `next C a k u` is at most the key of `next C a l v`.

Source: extension monotonicity proved here. -/
theorem next_mono {C a k l u v} (ha : a ≤ C) (hu : u ≤ C) (hv : v ≤ C)
    (le : key C k u ≤ key C l v) :
    let p := next C a k u; let q := next C a l v
    key C p.1 p.2 ≤ key C q.1 q.2 := by
  have ord := (key_le_iff hu hv).mp le
  unfold next; dsimp only
  split <;> split <;> apply (key_le_iff (by omega) (by omega)).mpr <;> omega

end Cslib.Algorithms.Lean.OfflinePacking.OpenBinScore
