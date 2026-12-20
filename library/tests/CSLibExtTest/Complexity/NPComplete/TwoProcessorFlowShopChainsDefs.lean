/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopChainsDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopChains

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : TwoProcessorFlowShopChainsInstance) :
    twoProcessorFlowShopChainsDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorFlowShopChainsFeasible i := by
  simp [twoProcessorFlowShopChainsDec, bitDecode_bitEncode]

/-- Arcs that increase the job index form no cycle. -/
private theorem acyclic_of_lt {n : ℕ} (l : List (ℕ × ℕ)) (h : ∀ a ∈ l, a.1 < a.2) (j : Fin n) :
    ¬ Relation.TransGen (fun j k : Fin n => ((j : ℕ), (k : ℕ)) ∈ l) j j := by
  have key : ∀ a b : Fin n,
      Relation.TransGen (fun j k : Fin n => ((j : ℕ), (k : ℕ)) ∈ l) a b → (a : ℕ) < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact fun hj => lt_irrefl _ (key j j hj)

/-- Two jobs of two unit tasks on two processors, arcs `arcs`, deadline `D`. -/
private abbrev two (arcs : List (ℕ × ℕ)) (D : ℕ) : TwoProcessorFlowShopChainsInstance :=
  ((2, [[1, 1], [1, 1]], D), arcs)

private theorem chain_wellFormed (D : ℕ) (hD : 0 < D) : WellFormed (two [(0, 1)] D) :=
  ⟨⟨Nat.two_pos, by simp, hD⟩, rfl, by simp, by simp, by simp, acyclic_of_lt _ (by simp)⟩

/-- Job `1` starts on processor `0` at `2`, when job `0` leaves processor `1`. -/
private theorem chain_four : TwoProcessorFlowShopChainsFeasible (two [(0, 1)] 4) :=
  ⟨fun p j => 2 * j.1 + p.1, by decide, by decide, by decide, by unfold Arc; decide⟩

/-- The chain forces job `1` to start at `2` and end at `4`, past the deadline `3`. -/
private theorem chain_three : ¬ TwoProcessorFlowShopChainsFeasible (two [(0, 1)] 3) := by
  rintro ⟨σ, hend, -, hord, harc⟩
  have a := harc ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Arc]) ⟨1, by decide⟩ ⟨0, by decide⟩
    rfl rfl
  have o0 := hord ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩
  have o1 := hord ⟨0, by decide⟩ (by decide) ⟨1, by decide⟩
  have e := hend ⟨1, by decide⟩ ⟨1, by decide⟩
  change σ _ _ + 1 ≤ σ _ _ at a
  change σ ⟨0, by decide⟩ ⟨0, by decide⟩ + 1 ≤ σ ⟨1, by decide⟩ ⟨0, by decide⟩ at o0
  change σ ⟨0, by decide⟩ ⟨1, by decide⟩ + 1 ≤ σ ⟨1, by decide⟩ ⟨1, by decide⟩ at o1
  change σ _ _ + 1 ≤ 3 at e
  omega

/-- Without the arc the jobs overlap and both end by `3`. -/
example : TwoProcessorFlowShopChainsFeasible (two [] 3) :=
  ⟨fun p j => j.1 + p.1, by decide, by decide, by decide, by unfold Arc; decide⟩

/-- The decision problem accepts the encoding of the chain with deadline `4`. -/
example : twoProcessorFlowShopChainsDec (bitEncode (two [(0, 1)] 4)) = true := by
  simp [twoProcessorFlowShopChainsDec, bitDecode_bitEncode, chain_wellFormed 4 (by decide),
    chain_four]

/-- It rejects the encoding of the well-formed chain with deadline `3`. -/
example : WellFormed (two [(0, 1)] 3) ∧
    twoProcessorFlowShopChainsDec (bitEncode (two [(0, 1)] 3)) = false :=
  ⟨chain_wellFormed 3 (by decide), by
    simp [twoProcessorFlowShopChainsDec, bitDecode_bitEncode, chain_three]⟩

/-- Malformed: three processors, though one job of three unit tasks fits by `3`. -/
example : TwoProcessorFlowShopChainsFeasible ((3, [[1, 1, 1]], 3), []) ∧
    ¬ WellFormed (((3, [[1, 1, 1]], 3), []) : TwoProcessorFlowShopChainsInstance) :=
  ⟨⟨fun p _ => p.1, by decide, by decide, by decide, by unfold Arc; decide⟩,
    fun h => absurd h.2.1 (by decide)⟩

/-- Malformed: the cycle `0 → 1 → 0`. -/
example : ¬ WellFormed (two [(0, 1), (1, 0)] 9) := fun h =>
  h.2.2.2.2.2 ⟨0, by decide⟩ (.tail (b := ⟨1, by decide⟩) (.single (by simp [Arc]))
    (by simp [Arc]))

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorFlowShopChainsDec [true] = false := by
  have h : bitDecode (α := TwoProcessorFlowShopChainsInstance) [true] = none := rfl
  simp [twoProcessorFlowShopChainsDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopChains
