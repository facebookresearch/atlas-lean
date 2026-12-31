/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Periodic.SharkovskyForcing
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Sharkovsky forcing on an open unbounded interval

The orbit `0 → 1 → 2 → 0` has least period three. The strict order handles
every other positive least period on the same interval.
-/

open Set Function WantedExt.Dynamics.SharkovskyForcingWanted
open WantedExt.Dynamics.SharkovskyOrder

noncomputable section
namespace SharkovskyForcingTest

private abbrev J := Ioi (-1 : ℝ)

private def T (x : J) : J :=
  ⟨max 0 (min (x.val + 1) (4 - 2 * x.val)), (show (-1 : ℝ) < 0 by norm_num).trans_le
    (le_max_left 0 _)⟩

private lemma cont : Continuous T := by
  unfold T
  fun_prop

private def p : J := ⟨0, by norm_num [J]⟩

private lemma three : minimalPeriod T p = 3 := by
  have h : IsPeriodicPt T 3 p := by
    change T (T (T p)) = p
    apply Subtype.ext
    norm_num [T, p]
  have hne : T p ≠ p := by
    intro he
    have he' := congrArg Subtype.val he
    norm_num [T, p] at he'
  exact (Nat.prime_three.eq_one_or_self_of_dvd _ h.minimalPeriod_dvd).resolve_left
    (fun he => hne (minimalPeriod_eq_one_iff_isFixedPt.mp he))

private lemma first (n : ℕ+) (hn : (n : ℕ) ≠ 3) : sharkovskyGT 3 n := by
  have he : twoExp 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hu : (ordCompl[2] ((3 : ℕ+) : ℕ)) = 3 := by
    have h : 2 ^ twoExp 3 * ordCompl[2] ((3 : ℕ+) : ℕ) = 3 :=
      Nat.ordProj_mul_ordCompl_eq_self 3 2
    rwa [he, Nat.pow_zero, Nat.one_mul] at h
  have hodd : (ordCompl[2] (n : ℕ)) % 2 = 1 :=
    (Nat.mod_two_eq_zero_or_one _).resolve_left (fun h =>
      (Nat.not_dvd_ordCompl Nat.prime_two n.property.ne') (Nat.dvd_of_mod_eq_zero h))
  have hre : 2 ^ twoExp n * ordCompl[2] (n : ℕ) = (n : ℕ) :=
    Nat.ordProj_mul_ordCompl_eq_self _ _
  dsimp only [sharkovskyGT]
  rw [he, hu]
  by_cases hv : twoExp n = 0
  · rw [hv, Nat.pow_zero, Nat.one_mul] at hre
    omega
  · have h₁ : 1 ≤ ordCompl[2] (n : ℕ) := Nat.ordCompl_pos 2 n.property.ne'
    rcases h₁.eq_or_lt with h₁ | h₁
    · exact Or.inr (Or.inl ⟨by decide, h₁.symm⟩)
    · exact Or.inl ⟨by decide, h₁, Or.inl (Nat.pos_of_ne_zero hv)⟩

-- The case n = 3 uses the witness directly because the order is strict.
example (n : ℕ+) : ∃ x : J, minimalPeriod T x = (n : ℕ) := by
  by_cases hn : (n : ℕ) = 3
  · exact ⟨p, three.trans hn.symm⟩
  have hJ : J.Nontrivial := ⟨0, by norm_num [J], 1, by norm_num [J], by norm_num⟩
  exact sharkovsky_forcing J (by unfold J; infer_instance) hJ T cont 3 ⟨p, three⟩ n
    (first n hn)

end SharkovskyForcingTest
