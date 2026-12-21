/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesFixedKMemNP

/-!
# Certificates at the isolated-vertex boundary

For the same fixed `k`, an edgeless graph on `k` vertices has a short accepting certificate,
whereas one on `k + 1` vertices cannot have one.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesFixedKMemNP

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques (PartitionIntoCliquesInstance)
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesFixedK

private def isolated (n k : ℕ) := bitEncode ((n, [], k) : PartitionIntoCliquesInstance)

example (k : ℕ) (hk : 3 ≤ k) :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (isolated k k).length ∧ R (isolated k k, w)) ∧
      ¬∃ w : List Bool, w.length ≤ p.eval (isolated (k + 1) k).length ∧
        R (isolated (k + 1) k, w) := by
  obtain ⟨p, R, hp, hR⟩ := partitionIntoCliquesFixedK_mem_NP k hk
  refine ⟨p, R, hp, (hR _).mp ?_, fun h => ?_⟩
  · simp only [isolated, partitionIntoCliquesFixedKDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨⟨⟨⟨List.nodup_nil, by simp⟩, Nat.lt_of_lt_of_le (by decide : 0 < 3) hk,
      le_rfl⟩, rfl⟩, k, le_rfl, id, ?_⟩
    exact fun _ _ hu _ hv hne => (hne (Eq.trans hu (Eq.symm hv))).elim
  · have hfalse := (hR _).mpr h
    simp only [isolated, partitionIntoCliquesFixedKDec, bitDecode_bitEncode, decide_eq_true_eq]
      at hfalse
    obtain ⟨_, t, ht, c, hc⟩ := hfalse
    have hinj : Function.Injective c := by
      intro u v heq
      by_contra hne
      rcases (hc (c v) heq rfl hne).2 with hmem | hmem <;> exact List.not_mem_nil hmem
    have hcard : k + 1 ≤ t := by
      simpa using Fintype.card_le_of_injective c hinj
    exact Nat.not_succ_le_self k (hcard.trans ht)

end CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesFixedKMemNP
