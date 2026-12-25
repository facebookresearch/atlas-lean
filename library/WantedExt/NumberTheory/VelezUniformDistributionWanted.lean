/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceCharacteristicRoots

import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.Recurrences.SubsequenceSecondOrderRecurrence
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceDivisibility
public import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceInitialZero
public import MathlibExt.NumberTheory.Recurrences.RegularRecurrencePeriods
public import MathlibExt.NumberTheory.Recurrences.UniformDistributionMod
public import MathlibExt.NumberTheory.VelezUniformDistributionUniformlyDistributedModTwoPowIff
public import MathlibExt.NumberTheory.VelezUniformDistributionUniformlyDistributedModPrimeIff

namespace MetaMathlibExt

@[expose] public section

/-- A constant sequence has restricted period `1` modulo every `m` (witnessed by the multiplier
`1`).

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Section 1. -/
public theorem recurrenceRestrictedPeriodMod_const (c : ℤ) (m : ℕ) :
    recurrenceRestrictedPeriodMod (fun _ => c) m = 1 := by
  have hmem : 1 ∈ {f | 0 < f ∧ ∃ M : ℤ, IsCoprime M m ∧
      ∀ n : ℕ, (fun _ : ℕ => c) (n + f) ≡ M * (fun _ : ℕ => c) n [ZMOD m]} :=
    ⟨one_pos, 1, isCoprime_one_left, fun _ => by simp [Int.ModEq.refl]⟩
  apply le_antisymm (Nat.sInf_le hmem)
  refine Nat.one_le_iff_ne_zero.mpr fun h => ?_
  rcases Nat.sInf_eq_zero.mp h with h0 | h0
  · exact lt_irrefl 0 h0.1
  · exact (Set.eq_empty_iff_forall_notMem.mp h0) 1 hmem

/-- **Lemma 2.2 (v).** If `b` is odd and `w₀, w₁` are not both even, then `w` is `2`-irregular
iff `a` is even, `b` is odd and `w₀, w₁` are odd; in that case `2 ∣ D` and every `w_n` is odd.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Lemma 2.2 (v) (`integers-2025-A1-lem-2-2`). -/
public theorem_wanted not_isRegularMod_two_iff
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) (hb : ¬ (2 : ℤ) ∣ b)
        (hw01 : ¬ ((2 : ℤ) ∣ w 0 ∧ (2 : ℤ) ∣ w 1)) :
    (¬ IsRegularMod w 2 ↔ (2 : ℤ) ∣ a ∧ ¬ (2 : ℤ) ∣ b ∧ ¬ (2 : ℤ) ∣ w 0 ∧ ¬ (2 : ℤ) ∣ w 1) ∧
      (¬ IsRegularMod w 2 → (2 : ℤ) ∣ a ^ 2 + 4 * b ∧ ∀ n : ℕ, ¬ (2 : ℤ) ∣ w n)

end

end MetaMathlibExt
