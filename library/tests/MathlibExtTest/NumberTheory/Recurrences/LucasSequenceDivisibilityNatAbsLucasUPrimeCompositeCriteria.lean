/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityNatAbsLucasUPrimeCompositeCriteria

namespace MathlibExtTest.NumberTheory.Recurrences

namespace LucasSequenceDivisibilityNatAbsLucasUPrimeCompositeCriteria

open MetaMathlibExt

private theorem nondegenerate (L : LucasSequenceParams) (hp : L.p ≠ 0)
    (h₁ : L.p ^ 2 ≠ L.q) (h₂ : L.p ^ 2 ≠ 2 * L.q) (h₃ : L.p ^ 2 ≠ 3 * L.q)
    (h₄ : L.p ^ 2 ≠ 4 * L.q) : IsNondegenerateLucasPair L.p L.q := by
  refine ⟨L.q_ne_zero, ?_⟩
  intro α β hs hm h
  rcases lucas_degenerate_cases L.p L.q α β hs hm (lucasU L) (lucasV L)
      ⟨rfl, rfl, lucasU_add_two L⟩ rfl rfl (lucasV_add_two L) (.inr h) with
    hq | ⟨m, _, h' | h' | h' | h' | h'⟩
  · exact L.q_ne_zero hq.1
  · exact h₄ (by rw [h'.2.1, h'.2.2.1]; ring)
  · exact hp h'.2.1
  · exact h₁ (by rw [h'.2.1, h'.2.2.1])
  · exact h₂ (by rw [h'.2.1, h'.2.2.1]; ring)
  · exact h₃ (by rw [h'.2.1, h'.2.2.1]; ring)

private def params : LucasSequenceParams := ⟨3, 1, by decide⟩

example : 2 ≤ (lucasU params 7).natAbs.primeFactors.card := by
  have h := natAbs_lucasU_prime_composite_criteria params
    (nondegenerate params (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide)
  exact (h.1 7 (by decide) (by decide) (by decide) ⟨1, by decide⟩ (by decide)).2.2

example : 13 < (lucasU params 7).natAbs ∧ 13 ∣ (lucasU params 7).natAbs := by
  have h := natAbs_lucasU_prime_composite_criteria params
    (nondegenerate params (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide)
  obtain ⟨hd, hb⟩ := h.2.2.2 7 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [params]) (by norm_num [params])
  have hlt := hb (by decide) (by decide)
  exact ⟨hlt, hd hlt⟩

example : 11 < (lucasU ⟨4, 1, by decide⟩ 5).natAbs ∧
    11 ∣ (lucasU ⟨4, 1, by decide⟩ 5).natAbs := by
  have h := natAbs_lucasU_prime_composite_criteria ⟨4, 1, by decide⟩
    (nondegenerate _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide)
  obtain ⟨hd, hb⟩ := h.2.1 5 (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num)
  have hlt := hb (by decide) (by decide)
  exact ⟨hlt, hd hlt⟩

example : ∃ C : ℕ, ∀ p : ℕ, p.Prime → C ≤ p →
    2 * p + 1 < (lucasU ⟨1, 2, by decide⟩ p).natAbs := by
  have h := natAbs_lucasU_prime_composite_criteria ⟨1, 2, by decide⟩
    (nondegenerate _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide)
  exact h.2.2.1 (by decide)

end LucasSequenceDivisibilityNatAbsLucasUPrimeCompositeCriteria

end MathlibExtTest.NumberTheory.Recurrences
