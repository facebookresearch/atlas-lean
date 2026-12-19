/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ExternalMacroDataCompressionFixedPointerCost

/-!
# Fixed-cost external macro compression tests

Tests for `externalMacroDataCompressionFixedPointerCostDec` and
`externalMacroDataCompressionFixedPointerCost_mem_NP`:
- a yes-instance with a separate literal dictionary `D` and four pointers in `C` (`h = 2`, `B = 11`
  for a word of length 12);
- a yes-instance with a nested pointer inside the dictionary `D` (`h = 2`, `B = 14` for a word of
  length 16);
- the empty word over the empty alphabet (`k = 0`, `B = 1`) for every `h ≥ 2`;
- a no-instance with a letter outside the alphabet (`k = 2`, `s = [2]`);
- a no-instance with bound `B = 0`;
- a no-instance on the malformed empty bitstring `[]`;
- a well-formed no-instance whose budget `B = 1` is too small for `[0, 1]` at `h = 2`;
- NP membership instantiated at `h = 2`.
-/

namespace CSLibExtTest.Complexity.NPComplete.ExternalMacroDataCompressionFixedPointerCost

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompression
open MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompressionFixedPointerCost

example : externalMacroDataCompressionFixedPointerCostDec 2
    (bitEncode (2, [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0], 11)) = true := by
  classical
  simp only [externalMacroDataCompressionFixedPointerCostDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  let d : List MacroSymbol := [.inl 0, .inl 1, .inl 0]
  let c : List MacroSymbol := [.inr 0, .inr 0, .inr 0, .inr 0]
  let σ : ℕ → List MacroSymbol := fun _ => d
  refine ⟨by simp [WellFormed], d, c, by simp [IsOver, d], by simp [IsOver, c],
    by decide, σ, fun _ _ => ⟨[], [], rfl⟩, ?_⟩
  refine .head ⟨[], [.inr 0, .inr 0, .inr 0], 0, rfl, rfl⟩ ?_
  refine .head ⟨d, [.inr 0, .inr 0], 0, rfl, rfl⟩ ?_
  refine .head ⟨d ++ d, [.inr 0], 0, by simp [d, σ], rfl⟩ ?_
  exact .single ⟨d ++ d ++ d, [], 0, by simp [d, σ], by simp [d, σ]⟩

example : externalMacroDataCompressionFixedPointerCostDec 2
    (bitEncode (2, [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], 14)) = true := by
  classical
  simp only [externalMacroDataCompressionFixedPointerCostDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  let u : List MacroSymbol := [.inl 0, .inl 1]
  let v : List MacroSymbol := [.inr 0, .inr 0]
  let d : List MacroSymbol := u ++ v
  let c : List MacroSymbol := [.inr 1, .inr 1, .inr 1, .inr 1]
  let σ : ℕ → List MacroSymbol := fun p => if p = 0 then u else v
  refine ⟨by simp [WellFormed], d, c, by simp [IsOver, d, u, v], by simp [IsOver, c],
    by decide, σ, fun p _ => ?_, ?_⟩
  · by_cases hp : p = 0
    · exact ⟨[], v, by simp [σ, hp, d]⟩
    · exact ⟨u, [], by simp [σ, hp, d]⟩
  · have step1 : ∀ x y : List MacroSymbol,
        Relation.ReflTransGen (ReplaceStep σ) (x ++ .inr 1 :: y) (x ++ u ++ u ++ y) := by
      intro x y
      refine .head ⟨x, y, 1, rfl, rfl⟩ ?_
      refine .head ⟨x, .inr 0 :: y, 0, by simp [σ, v], rfl⟩ ?_
      exact .single ⟨x ++ u, y, 0, by simp [σ, u], by simp [σ, u, List.append_assoc]⟩
    have h1 := step1 [] [.inr 1, .inr 1, .inr 1]
    have h2 := step1 (u ++ u) [.inr 1, .inr 1]
    have h3 := step1 (u ++ u ++ u ++ u) [.inr 1]
    have h4 := step1 (u ++ u ++ u ++ u ++ u ++ u) []
    simpa [c, u, List.append_assoc] using ((h1.trans h2).trans h3).trans h4

example (h : ℕ) (hh : 2 ≤ h) : externalMacroDataCompressionFixedPointerCostDec h
    (bitEncode (0, ([] : List ℕ), 1)) = true := by
  classical
  simp only [externalMacroDataCompressionFixedPointerCostDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  exact ⟨⟨by simp, by change 0 < h; omega, Nat.zero_lt_one⟩, [], [], by simp [IsOver],
    by simp [IsOver], by simp [pointerCount], fun _ => [], fun _ _ => ⟨[], [], rfl⟩, .refl⟩

example : externalMacroDataCompressionFixedPointerCostDec 2
    (bitEncode (2, [2], 5)) = false := by
  classical
  simp [externalMacroDataCompressionFixedPointerCostDec, WellFormed, withCost]

example : externalMacroDataCompressionFixedPointerCostDec 2
    (bitEncode (0, ([] : List ℕ), 0)) = false := by
  classical
  simp [externalMacroDataCompressionFixedPointerCostDec, WellFormed, withCost]

example : externalMacroDataCompressionFixedPointerCostDec 2 [] = false := rfl

example : externalMacroDataCompressionFixedPointerCostDec 2
    (bitEncode (2, [0, 1], 1)) = false := by
  classical
  simp only [externalMacroDataCompressionFixedPointerCostDec, bitDecode_bitEncode,
    decide_eq_false_iff_not, not_and]
  intro _ ⟨D, C, _, _, hcost, σ, _, hr⟩
  dsimp only [withCost] at hcost
  have hlen : C.length ≤ 1 := by omega
  have hpc : pointerCount C = 0 := by
    have : C.length + pointerCount C ≤ 1 := by omega
    cases C with
    | nil => rfl
    | cons a l =>
      simp only [List.length_cons, pointerCount, List.countP_cons] at this ⊢
      have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst hl
      simp only [List.countP_nil] at this ⊢
      cases a <;> simp at this ⊢
  cases hr using Relation.ReflTransGen.head_induction_on with
  | refl => simp at hlen
  | head step _ =>
    obtain ⟨x, y, p, rfl, _⟩ := step
    simp [pointerCount, List.countP_append, List.countP_cons] at hpc

example : externalMacroDataCompressionFixedPointerCostDec 2 ∈ Cslib.Complexity.NP :=
  externalMacroDataCompressionFixedPointerCost_mem_NP 2 le_rfl

end CSLibExtTest.Complexity.NPComplete.ExternalMacroDataCompressionFixedPointerCost
