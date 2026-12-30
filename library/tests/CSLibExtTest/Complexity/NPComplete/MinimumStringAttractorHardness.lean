/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumStringAttractorHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # SAT reduces to MINIMUM STRING ATTRACTOR: preserved answers and NP-completeness -/

namespace CSLibExtTest.Complexity.NPComplete.MinimumStringAttractorHardness

open Cslib.Complexity Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor

-- One map accepts the empty formula and `(x₀ ∨ ¬x₁) ∧ x₁`, and rejects an empty clause, the
-- contradiction `x₀ ∧ ¬x₀` and a bit string that encodes no formula.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    minimumStringAttractorDec (f (encodeCNF [])) = true ∧
    minimumStringAttractorDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    minimumStringAttractorDec (f (encodeCNF [[]])) = false ∧
    minimumStringAttractorDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    minimumStringAttractorDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minimumStringAttractor
  refine ⟨f, hf, ?_⟩
  simp only [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  refine ⟨⟨fun _ => true, by simp⟩, ⟨fun _ => true, by simp⟩, fun ⟨v, hv⟩ => ?_,
    fun ⟨v, hv⟩ => ?_, by simp [satDec_of_decodeCNF_eq_none (x := [true]) rfl]⟩
  · simpa using hv [] (by simp)
  · have h₁ := hv [(0, true)] (by simp)
    have h₂ := hv [(0, false)] (by simp)
    simp_all

-- With its membership in NP, MINIMUM STRING ATTRACTOR is NP-complete.
example : NPComplete minimumStringAttractorDec :=
  NPComplete.mk minimumStringAttractor_mem_NP (NPHard.of_polyManyOneRed
    CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_minimumStringAttractor)

-- The reduction writes the two pairs `3 4` and `4 5` for the single edge `(0, 1)`. Every edge
-- dominating set contains this edge, so three positions are enough and two are not.
example : minimumStringAttractorDec
    (bitEncode (([3, 4, 4, 5], 3) : MinimumStringAttractorInstance)) = true := by
  classical
  simp only [minimumStringAttractorDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨{0, 1, 3}, ⟨by simp, fun i j hij hj => ?_⟩, by decide⟩
  change j < 4 at hj
  rcases (by omega : i = 0 ∨ i = 1 ∨ j = 3 ∨ i = 2 ∧ j = 2) with rfl | rfl | rfl | ⟨rfl, rfl⟩
  · exact ⟨0, j, hij, hj, rfl, 0, by simp, le_rfl, hij⟩
  · exact ⟨1, j, hij, hj, rfl, 1, by simp, le_rfl, hij⟩
  · exact ⟨i, 3, hij, hj, rfl, 3, by simp, hij, le_rfl⟩
  · exact ⟨1, 1, le_rfl, by decide, rfl, 1, by simp, le_rfl, le_rfl⟩

example : minimumStringAttractorDec
    (bitEncode (([3, 4, 4, 5], 2) : MinimumStringAttractorInstance)) = false := by
  classical
  simp only [minimumStringAttractorDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨Γ, hΓ, hp⟩
  have marked (i : ℕ) (hi : i < 4) :
      ∃ x ∈ Γ, x < 4 ∧ substring [3, 4, 4, 5] x x = substring [3, 4, 4, 5] i i := by
    obtain ⟨i', j', hij, hj, he, x, hx, h₁, h₂⟩ := hΓ.2 i i le_rfl hi
    change j' < 4 at hj
    have hl := congrArg List.length he
    simp only [substring, List.length_take, List.length_drop, List.length_cons,
      List.length_nil] at hl
    obtain ⟨rfl, rfl⟩ : j' = i' ∧ x = i' := by omega
    exact ⟨x, hx, hj, he⟩
  obtain ⟨a, ha, ha4, ea⟩ := marked 0 (by decide)
  obtain ⟨b, hb, hb4, eb⟩ := marked 1 (by decide)
  obtain ⟨c, hc, hc4, ec⟩ := marked 3 (by decide)
  have hab : a ≠ b := fun h => by subst h; exact absurd (ea.symm.trans eb) (by decide)
  have hac : a ≠ c := fun h => by subst h; exact absurd (ea.symm.trans ec) (by decide)
  have hbc : b ≠ c := fun h => by subst h; exact absurd (eb.symm.trans ec) (by decide)
  have h3 : ({a, b, c} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have := Finset.card_le_card (by simp [Finset.insert_subset_iff, ha, hb, hc] : {a, b, c} ⊆ Γ)
  change Γ.card ≤ 2 at hp
  omega

end CSLibExtTest.Complexity.NPComplete.MinimumStringAttractorHardness
