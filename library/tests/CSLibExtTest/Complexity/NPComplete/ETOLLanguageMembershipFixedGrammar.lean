/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammarHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for fixed TOL grammar membership

The first grammar has no tables, so only the initial word is generated. The second
has a length-preserving step followed by growth.
-/

namespace CSLibExtTest.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammar

open MetaMathlibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammar
open MetaMathlibExt.BitstringEncoding

private def stationary : TOLGrammar := (3, [], 2)

example : membershipDec stationary ∈ Cslib.Complexity.NP :=
  fixedGrammar_mem_NP stationary (by simp [WellFormed, stationary])
    (by simp [EpsilonFree, stationary])

-- The payload `[false]` also decodes to 2, even though it is not the canonical payload.
example : membershipDec stationary (delimit [false]) = true := by
  classical
  have hd : bitDecode (α := List ℕ) (delimit [false]) = some [2] := by decide
  simp only [membershipDec, hd, decide_eq_true_eq]
  exact Relation.ReflTransGen.refl

example : membershipDec stationary [true] = false := rfl

example : membershipDec stationary [] = false := by
  classical
  have hd : bitDecode (α := List ℕ) [] = some [] := rfl
  simp only [membershipDec, hd, decide_eq_false_iff_not]
  intro h
  rcases Relation.ReflTransGen.cases_head h with h | ⟨_, ⟨_, ht, _⟩, _⟩
  · cases h
  · cases ht

private def growing : TOLGrammar := (2, [[(0, [1]), (1, [1, 1])]], 0)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∃ z : List Bool, z.length ≤ p.eval (bitEncode ([1, 1] : List ℕ)).length ∧
      R (bitEncode ([1, 1] : List ℕ), z) := by
  classical
  have hw : WellFormed growing := by
    simp [WellFormed, growing]
    constructor
    · rintro a w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    · intro a ha
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl <;> simp
  have he : EpsilonFree growing := by
    simp [EpsilonFree, growing]
    rintro a w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  obtain ⟨p, R, hR, hs⟩ := fixedGrammar_mem_NP growing hw he
  refine ⟨p, R, hR, (hs _).mp ?_⟩
  simp only [membershipDec, bitDecode_bitEncode, decide_eq_true_eq]
  have h₁ : Step growing [0] [1] :=
    ⟨[(0, [1]), (1, [1, 1])], by decide, [[1]], .cons (by decide) .nil, rfl⟩
  have h₂ : Step growing [1] [1, 1] :=
    ⟨[(0, [1]), (1, [1, 1])], by decide, [[1, 1]], .cons (by decide) .nil, rfl⟩
  exact (Relation.ReflTransGen.single h₁).tail h₂

-- The upper bound must apply to the very same grammar that witnesses the reduction.
example : ∃ G : TOLGrammar, WellFormed G ∧ EpsilonFree G ∧
    Cslib.Complexity.NPComplete (membershipDec G) := by
  obtain ⟨G, hw, he, hr⟩ := exists_fixedGrammar_satReduction
  exact ⟨G, hw, he, Cslib.Complexity.NPComplete.mk (fixedGrammar_mem_NP G hw he)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.CookLevin.Hardness.satDec_npHard hr)⟩

end CSLibExtTest.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammar
