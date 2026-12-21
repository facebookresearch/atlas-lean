/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbcConjecture
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.NumberTheory.AbcConjecture

open MetaMathlibExt UniqueFactorizationMonoid

private abbrev signedBound (ε C : ℝ) (a b c : ℤ) : Prop :=
  ((max (max a.natAbs b.natAbs) c.natAbs : ℕ) : ℝ) ≤
    C * ((∏ p ∈ (a * b * c).natAbs.primeFactors, (p : ℝ)) ^ (1 + ε))

-- Zero entries and negative signs use the signed statement directly.
example (h : AbcConjecture) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ signedBound ε C 0 1 1 ∧ signedBound ε C 1 0 1 ∧
      signedBound ε C 1 (-1) 0 ∧ signedBound ε C (-1) 0 (-1) := by
  obtain ⟨C, hC, hK⟩ := h ε hε
  refine ⟨C, hC, ?_, ?_, ?_, ?_⟩
  · exact hK 0 1 1 (by norm_num) (by norm_num)
  · exact hK 1 0 1 (by norm_num) (by norm_num)
  · exact hK 1 (-1) 0 (by norm_num) (by norm_num)
  · exact hK (-1) 0 (-1) (by norm_num) (by norm_num)

-- Both directions of each equivalence are available for the reusable predicates.
example (h : AbcConjecture) : AbcConjectureNat := abcConjecture_iff_nat.mp h
example (h : AbcConjectureNat) : AbcConjecture := abcConjecture_iff_nat.mpr h
example (h : AbcConjectureNat) : AbcConjectureFinite := abcConjectureNat_iff_finite.mp h
example (h : AbcConjectureFinite) : AbcConjectureNat := abcConjectureNat_iff_finite.mpr h
example (h : AbcConjecture) : AbcConjectureFinite := abcConjecture_iff_finite.mp h
example (h : AbcConjectureFinite) : AbcConjecture := abcConjecture_iff_finite.mpr h

-- The finite form uses a strict radical inequality.
example (h : AbcConjectureFinite) (ε : ℝ) (hε : 0 < ε) :
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧
      t.1.Coprime t.2.1 ∧
      ((radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) ^ (1 + ε) < t.2.2}.Finite :=
  h ε hε

-- The derived non-strict form uses the prime-factor product and `≤`.
example (h : AbcConjecture) (ε : ℝ) (hε : 0 < ε) :
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧
      Nat.Coprime t.1 t.2.1 ∧
      ((∏ q ∈ (t.1 * t.2.1 * t.2.2).primeFactors, (q : ℝ)) ^ (1 + ε) ≤ (t.2.2 : ℝ))}.Finite :=
  h.finite_le ε hε

end MathlibExtTest.NumberTheory.AbcConjecture
