/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Crypto.Protocols.Commitment.SomewhereExtractableHash

/-!
# Somewhere extractable hashes: tests

**A hash that extracts at its index.** Over the alphabet `Bool`, with one-bit digests and empty
openings, key generation at index `i` outputs the key `i` and the trapdoor `i`; the digest of `x` is
the bit `x i`, a value at position `i` is checked against the digest, and every value at another
position is accepted. Extraction returns the digest bit. Extraction is correct at every key, so the
keys are somewhere statistically binding; for the class of no admissible adversary families the
construction is a somewhere extractable hash (the keys reveal their index, so index hiding holds
only vacuously).

**A hash with no binding.** A verifier that accepts every value admits no correct extraction at any
position.
-/

namespace CSLibExtTest.Crypto.Protocols.Commitment.SomewhereExtractableHash

open Cslib.Crypto.Framework Cslib.Crypto.Protocols.Commitment
open Cslib.Crypto.Protocols.Commitment.SomewhereStatisticallyBindingHash
open Cslib.Crypto.Protocols.Commitment.SomewhereExtractableHash

/-! ### A hash that extracts at its index -/

-- Key generation at index `i`: the key `i` and the trapdoor `i`.
private noncomputable def genT (_ N : ℕ) (i : Fin N) : PMF (Fin N × Fin N) := PMF.pure (i, i)

-- The digest of `x` under the key `k` is the bit `x k`; a value at position `k` must equal the
-- digest, and any value at another position is accepted.
private def H (n N : ℕ) (k : Fin N) :
    VectorCommitmentScheme N Bool (Fin ((fun _ _ => 1) n N) → Bool)
      (Fin ((fun _ _ => 0) n N) → Bool) where
  commit x := fun _ => x k
  prove _ _ := Fin.elim0
  verify j u c _ := if j = k then decide (c 0 = u) else true

-- Extraction returns the digest bit.
private def ext (n N : ℕ) (_ : Fin N) (c : Fin ((fun _ _ => 1) n N) → Bool) : Bool := c 0

private theorem extractsAt_H (n N : ℕ) (i : Fin N) : ExtractsAt (H n N i) (ext n N i) i := by
  rw [extractsAt_iff]
  intro c u π h
  simpa [H, ext] using h

private theorem extractionCorrect_H : ExtractionCorrect genT ext H :=
  ExtractionCorrect.of_forall_mem_support fun n N _ i kt hkt => by
    rw [genT, PMF.support_pure, Set.mem_singleton_iff] at hkt
    subst hkt
    exact extractsAt_H n N i

-- The keys are somewhere statistically binding, by extraction correctness.
example : SomewhereStatisticallyBinding (keyGen genT) H :=
  extractionCorrect_H.somewhereStatisticallyBinding

example : keyGen genT 1 2 0 = PMF.pure 0 := by
  rw [keyGen_apply, genT, PMF.pure_map]

-- For the class of no admissible adversary families, the construction is a somewhere extractable
-- hash.
example : IsSomewhereExtractableHash (ℓ := fun _ _ => 1) (p := fun _ _ => 0) genT ext H
    (fun _ => Unit) fun _ => False := by
  rw [isSomewhereExtractableHash_iff]
  refine ⟨⟨1, fun _ _ => by simp⟩, ⟨0, fun _ _ => Nat.zero_le _⟩, ?_, fun _ hA => hA.1.elim,
    extractionCorrect_H⟩
  intro n N _ i k _ x j
  by_cases h : j = k <;> simp [H, h]

/-! ### A hash with no binding -/

-- Every value at every position is accepted.
private def H₀ : VectorCommitmentScheme 1 Bool Bool Unit where
  commit _ := true
  prove _ _ := ()
  verify _ _ _ _ := true

example (e : Bool → Bool) : ¬ ExtractsAt H₀ e 0 := by
  rw [extractsAt_iff]
  intro h
  have h₁ := h true true () rfl
  have h₂ := h true false () rfl
  rw [h₁] at h₂
  exact Bool.noConfusion h₂

end CSLibExtTest.Crypto.Protocols.Commitment.SomewhereExtractableHash
