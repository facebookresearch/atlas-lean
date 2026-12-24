/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CompoundSequenceFrobeniusCompoundSequenceMinimalGeneratingSetLeast
import Mathlib.Tactic.NormNum

/-!
# Tests for the minimal generating set of a compound-sequence semigroup

For `n = 1`, `a 1 = 2` and `b 1 = 3`, the compound sequence is `2, 3`, whose minimal generating
set has two elements, so every subset of `{2, 3}` with the same Frobenius number has at least
two elements.
-/

namespace MathlibExtTest.NumberTheory.CompoundSequenceFrobeniusCompoundSequenceMinimalGeneratingSetLeast

open MetaMathlibExt

/-- Every Frobenius-preserving subset of the compound sequence `2, 3` has two elements. -/
example (C' : Finset ℕ)
    (hC' : C' ⊆ (Finset.range 2).image (compoundSequence 1 (fun _ => 2) (fun _ => 3)))
    (hF : ∃ F : ℤ, IsGreatest {m : ℤ | ∀ s ∈ AddSubmonoid.closure (C' : Set ℕ), (s : ℤ) ≠ m} F ∧
      IsGreatest {m : ℤ | ∀ s ∈ AddSubmonoid.closure
        (((Finset.range 2).image (compoundSequence 1 (fun _ => 2) (fun _ => 3)) : Finset ℕ) :
          Set ℕ), (s : ℤ) ≠ m} F) :
    2 ≤ C'.card := by
  have hab : ∀ i ∈ Finset.Icc 1 1, 0 < (fun _ => 2) i ∧ (fun _ => 2) i < (fun _ => 3) i := by
    decide
  have hcop : ∀ i ∈ Finset.Icc 1 1, ∀ j ∈ Finset.Icc 1 1, j ≤ i →
      Nat.Coprime ((fun _ => 2) i) ((fun _ => 3) j) := by
    decide
  have h := (compoundSequence_minimal_generating_set_least 1 (fun _ => 2) (fun _ => 3) hab
    hcop).2 C' hC' hF
  have hdim := compoundSequence_embeddingDimension 1 (fun _ => 2) (fun _ => 3) hab hcop
  have hcount : ((Finset.Icc 1 1).filter fun i => (fun _ => 2) i = 1).card = 0 := by decide
  rw [hcount] at hdim
  have h1 := h.1
  simp only at hdim h1
  omega

end MathlibExtTest.NumberTheory.CompoundSequenceFrobeniusCompoundSequenceMinimalGeneratingSetLeast
