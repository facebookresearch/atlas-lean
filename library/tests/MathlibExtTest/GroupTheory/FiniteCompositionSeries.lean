/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.FiniteCompositionSeries
import Mathlib.Algebra.Group.PUnit
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! # Tests for finite composition series -/

-- Extract the series for the trivial group. A positive length would force its first quotient,
-- itself trivial, to be simple. Thus the construction really gives the length-zero boundary.
example : ∃ s : Fin 1 → Subgroup PUnit, s 0 = ⊥ ∧ s (Fin.last 0) = ⊤ := by
  obtain ⟨n, s, h0, hn, step⟩ := Subgroup.exists_composition_series PUnit
  cases n with
  | zero => exact ⟨s, h0, hn⟩
  | succ n =>
    obtain ⟨_, hN, hs⟩ := step 0
    have hne := QuotientGroup.nontrivial_iff.mp hs.toNontrivial
    exact (hne (Subsingleton.elim _ _)).elim

-- Unlike the trivial and simple cases, S₃ needs an intermediate term: its alternating subgroup
-- is proper, normal, and nontrivial. In particular the theorem cannot give a one-step chain.
example : ∃ (n : ℕ) (s : Fin (n + 1) → Subgroup (Equiv.Perm (Fin 3))),
    2 ≤ n ∧ s 0 = ⊥ ∧ s (Fin.last n) = ⊤ ∧ StrictMono s := by
  obtain ⟨n, s, h0, hn, step⟩ := Subgroup.exists_composition_series (Equiv.Perm (Fin 3))
  have hstrict : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    obtain ⟨hle, hN, hs⟩ := step i
    have hne := QuotientGroup.nontrivial_iff.mp hs.toNontrivial
    exact lt_of_le_not_ge hle (fun h ↦ hne (Subgroup.subgroupOf_eq_top.mpr h))
  refine ⟨n, s, ?_, h0, hn, hstrict⟩
  cases n with
  | zero => exact (bot_ne_top (h0.symm.trans hn)).elim
  | succ n =>
    cases n with
    | succ n => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    | zero =>
      obtain ⟨_, hN, hs⟩ := step 0
      change s 0 = ⊥ at h0
      change s 1 = ⊤ at hn
      change ((s 0).subgroupOf (s 1)).Normal at hN
      change IsSimpleGroup (s 1 ⧸ (s 0).subgroupOf (s 1)) at hs
      revert hs hN
      rw [h0, hn, Subgroup.bot_subgroupOf]
      intro _ hs
      have : IsSimpleGroup (Equiv.Perm (Fin 3)) :=
        (QuotientGroup.quotientBot.trans Subgroup.topEquiv).symm.isSimpleGroup
      rcases Subgroup.Normal.eq_bot_or_eq_top (alternatingGroup (Fin 3)) with h | h
      · exact ((alternatingGroup (Fin 3)).nontrivial_iff_ne_bot.mp inferInstance h).elim
      · have hi := alternatingGroup.index_eq_two (α := Fin 3)
        simp [h] at hi
