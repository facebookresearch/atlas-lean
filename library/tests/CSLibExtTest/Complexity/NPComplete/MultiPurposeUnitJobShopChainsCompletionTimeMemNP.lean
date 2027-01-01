/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTimeMemNP
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for NP membership of the two-machine unit-time job shop with chains

A single job uses the same machine twice. A noncanonical machine count must not cause rejection;
the two operations still need two time slots. Test both outcomes through the same NP verifier.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTimeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTime
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs (MPMWellFormed)

private abbrev instanceAt (B : ℕ) : MultiPurposeUnitJobShopChainsCompletionTimeInstance :=
  ((2, [[(1, [1]), (1, [1])]], B), [])

-- `[false]` decodes as two, whose canonical representation is `[false, true]`.
private def raw : List Bool :=
  delimit (delimit [false] ++ bitEncode (instanceAt 2).1.2)

private theorem accepted : multiPurposeUnitJobShopChainsCompletionTimeDec raw = true := by
  have hd : bitDecode raw = some (instanceAt 2) := rfl
  simp only [multiPurposeUnitJobShopChainsCompletionTimeDec, hd, decide_eq_true_eq]
  refine ⟨⟨by unfold MPMWellFormed; decide, by decide, by decide, by decide, by decide, ?_⟩,
    fun _ => 1, fun t => t.2.val, ⟨by decide, by decide, by decide⟩,
    by unfold Arc; decide, fun _ => 2, by decide, by decide⟩
  intro j h
  cases h with
  | single he | tail _ he => exact List.not_mem_nil he

private theorem rejected :
    multiPurposeUnitJobShopChainsCompletionTimeDec (bitEncode (instanceAt 1)) = false := by
  simp only [multiPurposeUnitJobShopChainsCompletionTimeDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, a, σ, hs, -, C, hc, hsum⟩
  have h := hs.2.2 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  have hlast := hc ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  change σ ⟨⟨0, _⟩, ⟨0, _⟩⟩ + 1 ≤ σ ⟨⟨0, _⟩, ⟨1, _⟩⟩ at h
  change C ⟨0, _⟩ = σ ⟨⟨0, _⟩, ⟨1, _⟩⟩ + 1 at hlast
  change ∑ j : Fin 1, C j ≤ 1 at hsum
  rw [Fin.sum_univ_one] at hsum
  change C ⟨0, _⟩ ≤ 1 at hsum
  omega

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval raw.length ∧ R (raw, w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode (instanceAt 1)).length ∧
      R (bitEncode (instanceAt 1), w) = true := by
  obtain ⟨p, R, hR, h⟩ := multiPurposeUnitJobShopChainsCompletionTime_mem_NP
  exact ⟨p, R, hR, (h _).mp accepted, fun hw => Bool.false_ne_true (rejected.symm.trans
    ((h _).mpr hw))⟩

end CSLibExtTest.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTimeMemNP
