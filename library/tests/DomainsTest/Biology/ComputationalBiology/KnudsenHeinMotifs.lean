/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.KnudsenHeinMotifs

/-! # Derivations and motifs of the Knudsen–Hein grammar

The derivation of the simple hairpin of the source's Example 2.1 (`s d d s s s d' d' s`, with
probability `p₁³p₂p₃q₁²q₂⁵q₃`), a structure with a multi-branch loop of degree `2` closing two
hairpins, and the types of a few loops.
-/

namespace DomainsTest.Biology.ComputationalBiology.KnudsenHeinMotifs

open Domains.Biology.ComputationalBiology.KnudsenHeinMotifs

-- The derivation of Example 2.1: `S → LS → sS → sLS → sdFd'S → sddFd'd'S → sddLSd'd'S → …`,
-- the structure `s d d s s s d' d' s`.
private abbrev hairpinExample : Derivation .S :=
  .sLS .lUnpaired
    (.sLS (.lPair (.fPair (.fLS .lUnpaired (.sLS .lUnpaired (.sL .lUnpaired))))) (.sL .lUnpaired))

example : size hairpinExample = 9 := by
  simp

-- The probability of Figure 2.
example (θ : Params) :
    weight θ hairpinExample = θ.p₁ ^ 3 * θ.p₂ * θ.p₃ * θ.q₁ ^ 2 * θ.q₂ ^ 5 * θ.q₃ := by
  simp only [weight_sLS, weight_sL, weight_lPair, weight_lUnpaired, weight_fPair, weight_fLS]
  ring

-- Two base pairs, in one helix closing one hairpin loop of three unpaired nucleotides.
example : basePairs hairpinExample = 2 := by
  simp [basePairs_def]

example : helices hairpinExample = 1 := by
  simp [helices_def]

example : loopCount (· == .hairpin) hairpinExample = 1 := by
  simp [loopType_def]

example : loopCount (· == .internal) hairpinExample = 0 := by
  simp [loopType_def]

-- A hairpin `d s s d'`, derived from `L`.
private abbrev hp : Derivation .L :=
  .lPair (.fLS .lUnpaired (.sL .lUnpaired))

-- A base pair closing a multi-branch loop of degree `2` with two hairpins inside:
-- `d d s s d' d s s d' d'`.
private abbrev multiExample : Derivation .S :=
  .sL (.lPair (.fLS hp (.sL hp)))

example : size multiExample = 10 := by
  simp

example : basePairs multiExample = 3 := by
  simp [basePairs_def]

example : helices multiExample = 3 := by
  simp [helices_def]

example : loopCount (· == .multiBranch 2) multiExample = 1 := by
  simp [loopType_def]

example : loopCount (· == .hairpin) multiExample = 2 := by
  simp [loopType_def]

-- The type of a loop is read from the helices among its derivations from `L`.
example : loopType [.lUnpaired, .lUnpaired] = .hairpin := by
  simp [loopType_def]

example : loopType [hp, .lUnpaired, .lUnpaired] = .rightBulge := by
  simp [loopType_def]

example : loopType [.lUnpaired, hp] = .leftBulge := by
  simp [loopType_def]

example : loopType [.lUnpaired, hp, .lUnpaired] = .internal := by
  simp [loopType_def]

example : loopType [hp, .lUnpaired, hp, hp] = .multiBranch 3 := by
  simp [loopType_def]

end DomainsTest.Biology.ComputationalBiology.KnudsenHeinMotifs
