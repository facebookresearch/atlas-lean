/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionForallZeckendorfRevMemIffMemLStarClosure

/-! # Finite reversals of maximal and proper blocks -/

open MetaMathlibExt

example : maxLStarBlock [1, 0] 0 ∈ lStarClosure [1, 0] := by
  have hn : maxLStarBlock [1, 0] 0 ≠ 0 := fun h => by
    have := congrFun h 0
    simp [maxLStarBlock] at this
  apply (forall_zeckendorfRev_mem_iff_mem_lStarClosure _ (by decide) (by decide) hn).mp
  intro n
  cases n with
  | zero => exact ⟨[], by simp, by simp, by simp [zeckendorfRev]⟩
  | succ n =>
    refine ⟨[(periodicTheta [1, 0] (n + 1), 0, n + 1)], ?_, by simp, ?_⟩
    · intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨Nat.succ_pos _, Nat.succ_pos _, Or.inl ⟨rfl, rfl⟩⟩
    · simp [zeckendorfRev, periodicTheta, maxLStarBlock]

example (n : ℕ) :
    zeckendorfRev n (fun i => if i = 0 then 1 else 0) ∈ periodicZeckendorfCollection [1, 1] := by
  have hn : (fun i : ℕ => if i = 0 then 1 else 0) ≠ (0 : ℕ → ℕ) :=
    fun h => by simpa using congrFun h 0
  apply (forall_zeckendorfRev_mem_iff_mem_lStarClosure _ (by decide) (by decide) hn).mpr
  refine Or.inl ⟨hn, {(0, 1)}, isLStarBlockSum_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · simp
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    refine ⟨by decide, fun i hi => ?_, by decide⟩
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi.2)
    subst i
    decide
  · intro i hi
    have : i = 0 := by
      by_contra h
      exact hi (ite_eq_right h)
    subst i
    simp

-- A strict decrease at the first digit starts a new maximal pattern at index one.
private def mixed (i : ℕ) : ℕ := if i = 0 then 1 else maxLStarBlock [2, 1] 1 i

example (n : ℕ) : zeckendorfRev n mixed ∈ periodicZeckendorfCollection [2, 1] := by
  have hn : mixed ≠ 0 := fun h => by simpa [mixed] using congrFun h 0
  apply (forall_zeckendorfRev_mem_iff_mem_lStarClosure _ (by decide) (by decide) hn).mpr
  refine Or.inr ⟨1, {(0, 0)}, isLStarBlockSum_iff.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact ⟨le_rfl, fun _ hi => (Nat.not_lt_zero _ hi.2).elim, by decide⟩
  · intro i hi
    have : i < 1 := by
      by_contra h
      exact hi (ite_eq_right h)
    have : i = 0 := by omega
    subst i
    simp
  · simp
  · intro i hi
    exact ite_eq_right (by omega : i ≠ 0)
