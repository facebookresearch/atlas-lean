/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespanMemNP

/-!
# `1|chains(l)|Cmax` NP membership tests

Four unit jobs in the chains `0 → 1` and `2 → 3` fit into the bound `4` with lag `1`, each chain's
second job running while the other chain waits out its lag. With lag `2` they do not fit: each
chain would have to start at time `0`. The verifier that NP membership provides, with its
polynomial bound on the length of certificates, accepts some certificate within the bound on the
first instance and none on the second.
-/

namespace CSLibExtTest.Complexity.NPComplete.SingleMachineChainsTimeLagMakespanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespan

/-- Unit jobs `0, 1, 2, 3` in the chains `0 → 1` and `2 → 3`, with lag `l` and bound `4`. -/
private abbrev twoChains (l : ℕ) : SingleMachineChainsTimeLagMakespanInstance :=
  ([1, 1, 1, 1], [[0, 1], [2, 3]], l, 4)

/-- With lag `1`, the jobs `0, 2, 1, 3` run in this order at the times `0, 1, 2, 3`. -/
private theorem twoChains_one :
    singleMachineChainsTimeLagMakespanDec (bitEncode (twoChains 1)) = true := by
  simp only [singleMachineChainsTimeLagMakespanDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, fun j => [0, 2, 1, 3].getD j 0, by unfold pt; decide,
    by unfold pt; decide, fun c hc k hk => ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
  have hk0 : k = 0 := by
    rcases hc with rfl | rfl <;> simp at hk <;> omega
  subst hk0
  rcases hc with rfl | rfl <;> unfold pt <;> decide

/-- With lag `2`, a chain whose second job completes by `4` starts at `0`, so both chains would
start at `0` on the one machine. -/
private theorem twoChains_two :
    singleMachineChainsTimeLagMakespanDec (bitEncode (twoChains 2)) = false := by
  simp only [singleMachineChainsTimeLagMakespanDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hK, hsep, hlag⟩
  have h₀₁ := hlag [0, 1] (by simp) 0 (by simp)
  have h₂₃ := hlag [2, 3] (by simp) 0 (by simp)
  have k₁ := hK 1 (by simp)
  have k₃ := hK 3 (by simp)
  have s₀₂ := hsep 0 (by simp) 2 (by simp) (by decide)
  simp only [pt, List.getD_cons_zero, List.getD_cons_succ] at h₀₁ h₂₃ k₁ k₃ s₀₂
  omega

open Classical in
/-- Of the encodings of the two instances, the verifier of the NP membership accepts some
certificate within its polynomial bound exactly on the one with lag `1`. -/
example : ∃ (q : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
      [bitEncode (twoChains 1), bitEncode (twoChains 2)].filter (fun x =>
        decide (∃ w : List Bool, w.length ≤ q.eval x.length ∧ V (x, w) = true)) =
          [bitEncode (twoChains 1)] := by
  obtain ⟨q, V, hV, hL⟩ := singleMachineChainsTimeLagMakespan_mem_NP
  exact ⟨q, V, hV, by simp [← hL, twoChains_one, twoChains_two]⟩

end CSLibExtTest.Complexity.NPComplete.SingleMachineChainsTimeLagMakespanMemNP
