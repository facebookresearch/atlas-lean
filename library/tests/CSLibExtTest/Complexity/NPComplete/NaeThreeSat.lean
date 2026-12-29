/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NaeThreeSat

/-!
# NOT-ALL-EQUAL 3-SAT belongs to NP: consumer shapes

The membership theorem in the form stated for the problem, and the verifier it provides: a
not-all-equal satisfiable instance has a certificate within the length bound that the verifier
accepts, and the verifier accepts no certificate for an undecodable bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete.NaeThreeSat

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.NaeThreeSat
open Cslib.Logic.LegacyPL

-- The theorem, in the form stated for the problem.
example : naeThreeSatDec ∈ Cslib.Complexity.NP := naeThreeSat_mem_NP

-- `NAE(x₀, x₁, x₁)` holds with `x₀ = true` and `x₁ = false`, so the verifier given by membership
-- accepts some certificate within its length bound.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ∃ w : List Bool,
      w.length ≤ p.eval (bitEncode ((2, [[(0, true), (1, true), (1, true)]]) :
        NaeThreeSatInstance)).length ∧
      R (bitEncode ((2, [[(0, true), (1, true), (1, true)]]) : NaeThreeSatInstance), w) = true := by
  classical
  obtain ⟨p, R, -, h⟩ := naeThreeSat_mem_NP
  refine ⟨p, R, (h _).1 ?_⟩
  simp only [naeThreeSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, [true, false], rfl, by
    unfold CNFClause.Satisfies CNFLiteral.Satisfies; decide⟩

-- A lone continuation bit decodes to no instance, so the verifier accepts no certificate for it.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false := by
  obtain ⟨p, R, -, h⟩ := naeThreeSat_mem_NP
  refine ⟨p, R, fun w hw => ?_⟩
  have hd : bitDecode (α := NaeThreeSatInstance) [true] = none := rfl
  have hn : naeThreeSatDec [true] = false := by simp [naeThreeSatDec, hd]
  by_contra hR
  have := (h [true]).2 ⟨w, hw, by simpa using hR⟩
  simp [hn] at this

end CSLibExtTest.Complexity.NPComplete.NaeThreeSat
