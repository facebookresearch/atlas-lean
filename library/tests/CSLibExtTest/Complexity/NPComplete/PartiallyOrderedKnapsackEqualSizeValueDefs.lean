/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartiallyOrderedKnapsackEqualSizeValueDefs

namespace MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsackEqualSizeValue

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open PartiallyOrderedKnapsack (PartiallyOrderedKnapsackInstance PartiallyOrderedKnapsackFeasible
  Precedes size value)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartiallyOrderedKnapsackInstance) :
    partiallyOrderedKnapsackEqualSizeValueDec (bitEncode i) = true ↔
      WellFormed i ∧ PartiallyOrderedKnapsackFeasible i := by
  simp [partiallyOrderedKnapsackEqualSizeValueDec, bitDecode_bitEncode]

/-- Two elements with sizes and values `s₀, v₀` and `s₁, v₁`, with `u₀ < u₁`, and bounds. -/
private abbrev chain (s₀ v₀ s₁ v₁ B K : ℕ) : PartiallyOrderedKnapsackInstance :=
  ([(s₀, v₀), (s₁, v₁)], [(0, 1)], B, K)

/-- The single pair `u₀ < u₁` is a strict partial order on two elements. -/
private theorem chain_strictOrder (s₀ v₀ s₁ v₁ B K : ℕ) :
    IsStrictOrder (Fin (chain s₀ v₀ s₁ v₁ B K).1.length) (Precedes (chain s₀ v₀ s₁ v₁ B K)) where
  irrefl a h := by
    simp only [Precedes, List.mem_singleton, Prod.mk.injEq] at h
    omega
  trans a b c h₁ h₂ := by
    simp only [Precedes, List.mem_singleton, Prod.mk.injEq] at h₁ h₂
    omega

/-- The decision problem accepts the chain `(1, 1) < (2, 2)` with `B = K = 3`. -/
example : partiallyOrderedKnapsackEqualSizeValueDec (bitEncode (chain 1 1 2 2 3 3)) = true := by
  have hw : WellFormed (chain 1 1 2 2 3 3) :=
    ⟨⟨by decide, chain_strictOrder .., by decide, by decide, by decide⟩, by decide⟩
  have hf : PartiallyOrderedKnapsackFeasible (chain 1 1 2 2 3 3) := by
    unfold PartiallyOrderedKnapsackFeasible Precedes size value; decide
  simp [partiallyOrderedKnapsackEqualSizeValueDec, bitDecode_bitEncode, hw, hf]

/-- With `B = 2` and `K = 2` only `{u₀}` fits, of value `1`: the well-formed instance is
rejected. -/
example : WellFormed (chain 1 1 2 2 2 2) ∧
    partiallyOrderedKnapsackEqualSizeValueDec (bitEncode (chain 1 1 2 2 2 2)) = false := by
  have hw : WellFormed (chain 1 1 2 2 2 2) :=
    ⟨⟨by decide, chain_strictOrder .., by decide, by decide, by decide⟩, by decide⟩
  refine ⟨hw, ?_⟩
  have hf : ¬ PartiallyOrderedKnapsackFeasible (chain 1 1 2 2 2 2) := by
    unfold PartiallyOrderedKnapsackFeasible Precedes size value; decide
  simp [partiallyOrderedKnapsackEqualSizeValueDec, bitDecode_bitEncode, hf]

/-- The parent accepts the chain `(1, 1) < (2, 3)` with `B = 3`, `K = 4`, but the restriction
rejects it, since `u₁` has size `2` and value `3`. -/
example : PartiallyOrderedKnapsack.WellFormed (chain 1 1 2 3 3 4) ∧
    PartiallyOrderedKnapsackFeasible (chain 1 1 2 3 3 4) ∧
    partiallyOrderedKnapsackEqualSizeValueDec (bitEncode (chain 1 1 2 3 3 4)) = false := by
  have hw : ¬ WellFormed (chain 1 1 2 3 3 4) := fun h => absurd (h.2 (2, 3) (by simp)) (by decide)
  exact ⟨⟨by decide, chain_strictOrder .., by decide, by decide, by decide⟩,
    by unfold PartiallyOrderedKnapsackFeasible Precedes size value; decide,
    by simp [partiallyOrderedKnapsackEqualSizeValueDec, bitDecode_bitEncode, hw]⟩

/-- Equal size and value do not excuse a zero size, which the parent rejects. -/
example : ¬ WellFormed (([(0, 0)], [], 1, 1) : PartiallyOrderedKnapsackInstance) := by
  rintro ⟨⟨-, -, h, -⟩, -⟩
  exact absurd (h (0, 0) (by simp)).1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : partiallyOrderedKnapsackEqualSizeValueDec [true] = false := by
  have h : bitDecode (α := PartiallyOrderedKnapsackInstance) [true] = none := rfl
  simp [partiallyOrderedKnapsackEqualSizeValueDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsackEqualSizeValue
