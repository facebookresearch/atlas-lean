/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ConnectedKSetLogRankMaxConnectedKSetLogRankNpHard
import CSLibExt.Computability.Complexity.Karp.CliqueComplete

/-! # Reductions to connected log-rank decision -/

open Cslib.Complexity Cslib.Complexity.Karp
open Domains.Biology.CancerGenomics.ConnectedKSetLogRank
open WantedExt.Biology.CancerGenomics.ConnectedKSetLogRankWanted

example : PolyManyOneRed vertexCoverDec maxConnectedKSetLogRankDec :=
  maxConnectedKSetLogRank_npHard _ vertexCoverDec_mem_NP

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ x, maxConnectedKSetLogRankDec (f x) = true ↔
      ∃ w, w.length ≤ x.length ∧ KGVerify.kgCheck .clique x w = true := by
  obtain ⟨f, hf, h⟩ := maxConnectedKSetLogRank_npHard _ cliqueDec_mem_NP
  exact ⟨f, hf, fun x => by rw [← h, KGVerify.cliqueDec_iff]⟩
