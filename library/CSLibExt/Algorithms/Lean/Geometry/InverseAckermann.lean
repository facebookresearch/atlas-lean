/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Inverse Ackermann function for Davenport–Schinzel sequences

The first row is ceiling division by two. Each subsequent row counts how many applications of
its predecessor are first needed to reach at most one. The inverse Ackermann function returns
the first positive row number whose value is at most three.

This is the one-argument hierarchy in *Computational Geometry*, ETH Zürich lecture notes,
autumn 2013, Chapter 12, p. 138, immediately before §12.1.
<https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2012.pdf>
-/

public section

namespace Cslib.Algorithms.Lean.Geometry.DavenportSchinzel

private def steps (f : ℕ → ℕ) (hf : ∀ n, f n ≤ (n + 1) / 2) (n : ℕ) : ℕ :=
  if h : n ≤ 1 then 0 else 1 + steps f hf (f n)
termination_by n
decreasing_by have := hf n; omega

private theorem steps_small {f : ℕ → ℕ} {hf : ∀ n, f n ≤ (n + 1) / 2} {n : ℕ}
    (hn : n ≤ 1) : steps f hf n = 0 := by
  rw [steps, dite_eq_left hn]

private theorem steps_large {f : ℕ → ℕ} {hf : ∀ n, f n ≤ (n + 1) / 2} {n : ℕ}
    (hn : 1 < n) : steps f hf n = 1 + steps f hf (f n) := by
  rw [steps, dite_eq_right (Nat.not_le.mpr hn)]

private theorem steps_le_half (f : ℕ → ℕ) (hf : ∀ n, f n ≤ (n + 1) / 2) (n : ℕ) :
    steps f hf n ≤ (n + 1) / 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 1
    · rw [steps_small hn]
      exact Nat.zero_le _
    rw [steps_large (Nat.lt_of_not_ge hn)]
    have hb := hf n
    by_cases hm : f n ≤ 1
    · rw [steps_small hm]
      omega
    have := ih (f n) (by omega)
    omega

private def rows : ℕ → {f : ℕ → ℕ // ∀ n, f n ≤ (n + 1) / 2}
  | 0 => ⟨fun n ↦ (n + 1) / 2, fun _ ↦ le_rfl⟩
  | k + 1 =>
    let f := rows k
    ⟨steps f.val f.property, steps_le_half f.val f.property⟩

/-- `inverseAckermannLevel k n` is the value at `n` of row `k + 1` of the ETH hierarchy.
Row `0` in this indexing is ceiling division by two. At each subsequent level, the value is
zero if `n ≤ 1`; otherwise it is one plus the value at the same level on the preceding level's
output. -/
def inverseAckermannLevel (k n : ℕ) : ℕ :=
  (rows k).val n

@[simp] theorem inverseAckermannLevel_zero (n : ℕ) :
    inverseAckermannLevel 0 n = (n + 1) / 2 := by
  simp [inverseAckermannLevel, rows]

@[simp] theorem inverseAckermannLevel_succ_of_le_one (k : ℕ) {n : ℕ} (hn : n ≤ 1) :
    inverseAckermannLevel (k + 1) n = 0 :=
  steps_small hn

theorem inverseAckermannLevel_succ_of_one_lt (k : ℕ) {n : ℕ} (hn : 1 < n) :
    inverseAckermannLevel (k + 1) n =
      1 + inverseAckermannLevel (k + 1) (inverseAckermannLevel k n) :=
  steps_large hn

private theorem steps_isLeast (f : ℕ → ℕ) (hf : ∀ n, f n ≤ (n + 1) / 2) (n : ℕ) :
    IsLeast { t : ℕ | (f^[t]) n ≤ 1 } (steps f hf n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 1
    · rw [steps_small hn]
      exact ⟨by simpa using hn, fun _ _ ↦ Nat.zero_le _⟩
    have hfn := hf n
    have ⟨hreaches, hmin⟩ := ih (f n) (by omega)
    rw [steps_large (Nat.lt_of_not_ge hn), Nat.add_comm]
    refine ⟨?_, ?_⟩
    · simpa only [Set.mem_ofPred_eq, Function.iterate_succ_apply] using hreaches
    · intro t ht
      cases t with
      | zero => exact (hn (by simpa using ht)).elim
      | succ t =>
        exact Nat.succ_le_succ (hmin (by simpa only [Set.mem_ofPred_eq,
          Function.iterate_succ_apply] using ht))

/-- Each higher row gives the first time its predecessor's iteration reaches at most one. -/
theorem inverseAckermannLevel_succ_isLeast (k n : ℕ) :
    IsLeast { t : ℕ | ((inverseAckermannLevel k)^[t]) n ≤ 1 }
      (inverseAckermannLevel (k + 1) n) :=
  steps_isLeast (rows k).val (rows k).property n

/-- The second row is the base-two ceiling logarithm (with value zero at zero). -/
theorem inverseAckermannLevel_one (n : ℕ) : inverseAckermannLevel 1 n = Nat.clog 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 1
    · rw [inverseAckermannLevel_succ_of_le_one 0 hn, Nat.clog_of_right_le_one hn]
    have hlt : 1 < n := Nat.lt_of_not_ge hn
    have hhalf : (n + 1) / 2 < n := by omega
    have harg : (n + 2 - 1) / 2 = (n + 1) / 2 := by omega
    rw [inverseAckermannLevel_succ_of_one_lt 0 hlt, inverseAckermannLevel_zero, ih _ hhalf,
      Nat.clog_of_one_lt (by decide : 1 < 2) hlt, harg, Nat.add_comm]

/-- The third row counts applications of the base-two ceiling logarithm until the value is at
most one. This is the iterated logarithm on natural inputs with this endpoint convention. -/
theorem inverseAckermannLevel_two_isLeast (n : ℕ) :
    IsLeast { t : ℕ | ((Nat.clog 2)^[t]) n ≤ 1 } (inverseAckermannLevel 2 n) := by
  have heq : inverseAckermannLevel 1 = Nat.clog 2 := funext inverseAckermannLevel_one
  simpa only [heq] using inverseAckermannLevel_succ_isLeast 1 n

/-- Each row of the hierarchy is at most ceiling division by two. -/
theorem inverseAckermannLevel_le_half (k n : ℕ) : inverseAckermannLevel k n ≤ (n + 1) / 2 :=
  (rows k).property n

open Filter in
/-- Each row of the hierarchy tends to infinity. -/
theorem tendsto_inverseAckermannLevel_atTop_atTop (k : ℕ) :
    Tendsto (inverseAckermannLevel k) atTop atTop := by
  rw [tendsto_atTop_atTop]
  induction k with
  | zero =>
    intro b
    refine ⟨2 * b, fun n hn ↦ ?_⟩
    rw [inverseAckermannLevel_zero]
    omega
  | succ k ih =>
    intro b
    induction b with
    | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
    | succ b ihb =>
      obtain ⟨N, hN⟩ := ihb
      obtain ⟨M, hM⟩ := ih N
      refine ⟨max M 2, fun n hn ↦ ?_⟩
      have hnM : M ≤ n := (le_max_left _ _).trans hn
      have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
      have hb := hN _ (hM n hnM)
      rw [inverseAckermannLevel_succ_of_one_lt k (by omega)]
      omega

private theorem level_succ_lt_of_three_lt {k n : ℕ} (h : 3 < inverseAckermannLevel k n) :
    inverseAckermannLevel (k + 1) n < inverseAckermannLevel k n := by
  have hn := (rows k).property n
  change inverseAckermannLevel k n ≤ (n + 1) / 2 at hn
  have hm := (rows (k + 1)).property (inverseAckermannLevel k n)
  change inverseAckermannLevel (k + 1) (inverseAckermannLevel k n) ≤
    (inverseAckermannLevel k n + 1) / 2 at hm
  rw [inverseAckermannLevel_succ_of_one_lt k (by omega)]
  omega

private theorem exists_level_le_three (n : ℕ) : ∃ k, inverseAckermannLevel k n ≤ 3 := by
  classical
  by_contra h
  have hlt (k : ℕ) : 3 < inverseAckermannLevel k n :=
    Nat.lt_of_not_ge fun hk ↦ h ⟨k, hk⟩
  have aux (k : ℕ) : inverseAckermannLevel k n + k ≤ inverseAckermannLevel 0 n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := level_succ_lt_of_three_lt (hlt k)
      omega
  have := aux (inverseAckermannLevel 0 n + 1)
  omega

/-- One-argument inverse Ackermann function for Davenport–Schinzel sequences. It is the least
positive row number `k` for which `inverseAckermannLevel (k - 1) n ≤ 3`. -/
def inverseAckermann (n : ℕ) : ℕ :=
  Nat.find (exists_level_le_three n) + 1

/-- The inverse is the least positive row number satisfying the threshold, including at zero. -/
theorem inverseAckermann_isLeast (n : ℕ) :
    IsLeast { k : ℕ | 1 ≤ k ∧ inverseAckermannLevel (k - 1) n ≤ 3 }
      (inverseAckermann n) := by
  refine ⟨⟨by simp [inverseAckermann], ?_⟩, ?_⟩
  · simpa [inverseAckermann] using Nat.find_spec (exists_level_le_three n)
  · intro k hk
    obtain ⟨hk, hlevel⟩ := hk
    have := Nat.find_min' (exists_level_le_three n) hlevel
    unfold inverseAckermann
    omega

end Cslib.Algorithms.Lean.Geometry.DavenportSchinzel
