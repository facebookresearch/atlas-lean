/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProtectedVotingQuota
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

/-- A core voter changes the outcome in `32` of the `64` coalitions. -/
example : (univ.filter (fun S : Finset (Fin 6) =>
    decide (58 ≤ ∑ i ∈ S, (![31,31,28,21,2,2] : Fin 6 → ℕ) i) !=
      decide (58 ≤ ∑ i ∈ (if (0 : Fin 6) ∈ S then S.erase 0 else insert 0 S),
        (![31,31,28,21,2,2] : Fin 6 → ℕ) i))).card = 32 :=
  protected_voting_quota.2.2 0

/-- An outsider changes the outcome in no coalition. -/
example : (univ.filter (fun S : Finset (Fin 6) =>
    decide (58 ≤ ∑ i ∈ S, (![31,31,28,21,2,2] : Fin 6 → ℕ) i) !=
      decide (58 ≤ ∑ i ∈ (if (5 : Fin 6) ∈ S then S.erase 5 else insert 5 S),
        (![31,31,28,21,2,2] : Fin 6 → ℕ) i))).card = 0 :=
  protected_voting_quota.2.2 5

/-- Influences through the Boolean-cube API: `1/2` for a core voter, `0` for an outsider. -/
example : BooleanCube.boolInfluence (fun x : BooleanCube.BoolCube 6 =>
    if 58 ≤ ∑ j, (if x j then (![31,31,28,21,2,2] : Fin 6 → ℕ) j else 0) then (1 : ℝ)
      else -1) 0 = 1 / 2 := by
  rw [protected_voting_influence]; norm_num

example : BooleanCube.boolInfluence (fun x : BooleanCube.BoolCube 6 =>
    if 58 ≤ ∑ j, (if x j then (![31,31,28,21,2,2] : Fin 6 → ℕ) j else 0) then (1 : ℝ)
      else -1) 5 = 0 := by
  rw [protected_voting_influence]; norm_num

/-- The generic criterion at quota `56` admits an unwanted coalition. -/
example : ¬ ∀ S : Finset (Fin 6),
    56 ≤ ∑ i ∈ S, (![31,31,28,21,2,2] : Fin 6 → ℕ) i ↔ 2 ≤ (S ∩ {0, 1, 2}).card := by
  rw [quota_rule_iff _ _ 2 56 (by norm_num) (by decide)]; decide +kernel

/-- At quota `59` the criterion still gives the two-of-three rule, but a winning pair ties. -/
example : ∀ S : Finset (Fin 6),
    59 ≤ ∑ i ∈ S, (![31,31,28,21,2,2] : Fin 6 → ℕ) i ↔ 2 ≤ (S ∩ {0, 1, 2}).card := by
  rw [quota_rule_iff _ _ 2 59 (by norm_num) (by decide)]; decide +kernel

example : ∑ i ∈ ({1, 2} : Finset (Fin 6)), (![31,31,28,21,2,2] : Fin 6 → ℕ) i = 59 := by
  decide

/-- At quota `60` the criterion excludes a required coalition. -/
example : ¬ ∀ S : Finset (Fin 6),
    60 ≤ ∑ i ∈ S, (![31,31,28,21,2,2] : Fin 6 → ℕ) i ↔ 2 ≤ (S ∩ {0, 1, 2}).card := by
  rw [quota_rule_iff _ _ 2 60 (by norm_num) (by decide)]; decide +kernel
