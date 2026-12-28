/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  Domains.Biology.CancerGenomics.ConnectedKSetLogRankMaxConnectedKSetLogRankNpHardOfExistsDegreeLe
import CSLibExt.Computability.Complexity.Karp.CliqueComplete

/-!
# Tests for NP-hardness under a vertex-degree bound

At exponent parameter two, the theorem supplies a reduction from exact-size vertex cover.
On a triangle the same reduction must accept a budget of two and reject a budget of one.
-/

namespace DomainsTest.Biology.CancerGenomics
namespace ConnectedKSetLogRankMaxConnectedKSetLogRankNpHardOfExistsDegreeLe

open Domains.Biology.CancerGenomics.ConnectedKSetLogRank
open WantedExt.Biology.CancerGenomics.ConnectedKSetLogRankWanted
open Cslib.Complexity Cslib.Complexity.Karp MetaMathlibExt.ComplexityTheory

example : ∃ C : ℝ, 0 < C ∧ ∃ f : List Bool → List Bool, IsPolyTime f ∧
    maxConnectedKSetLogRankVertexDegreeDec 2 C (f (encodeKG 2 3 [true, true, true])) = true ∧
    maxConnectedKSetLogRankVertexDegreeDec 2 C (f (encodeKG 1 3 [true, true, true])) = false := by
  obtain ⟨C, hC, h⟩ := maxConnectedKSetLogRank_npHard_of_exists_degree_le 2 (by norm_num)
  obtain ⟨f, hf, hred⟩ := h vertexCoverDec vertexCoverDec_npComplete.1
  refine ⟨C, hC, f, hf, ?_, ?_⟩
  · rw [← hred, vertexCoverDec, kgDec_encodeKG_eq_true]
    refine ⟨by decide, {0, 1}, by decide, ?_⟩
    change ∀ u v : Fin 3, (u ≠ v ∧ adjBits 3 [true, true, true] u v = true) →
      u ∈ ({0, 1} : Finset (Fin 3)) ∨ v ∈ ({0, 1} : Finset (Fin 3))
    decide
  · rw [← hred, ← Bool.not_eq_true, vertexCoverDec, kgDec_encodeKG_eq_true]
    rintro ⟨_, s, hs, hcover⟩
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hs
    have hn : ∀ w : Fin 3, ¬ ∀ u v : Fin 3, (u ≠ v ∧ adjBits 3 [true, true, true] u v = true) →
        u ∈ ({w} : Finset (Fin 3)) ∨ v ∈ ({w} : Finset (Fin 3)) := by decide
    exact hn w fun _ _ huv => hcover huv

end ConnectedKSetLogRankMaxConnectedKSetLogRankNpHardOfExistsDegreeLe
end DomainsTest.Biology.CancerGenomics
