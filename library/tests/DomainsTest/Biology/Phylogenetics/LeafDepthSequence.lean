/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.LeafDepthSequence
import Domains.Biology.Phylogenetics.StarTreeLeafDepthMetaconcept

/-! # Tests for the leaf depth sequence on one- and two-leaf stars -/

namespace LeafDepthSequenceTest

open WantedExt.Biology.LeafDepthMetaconceptWanted
open WantedExt.Biology.StarTreeLeafDepthMetaconceptWanted
open scoped NNReal

example (f : ℝ≥0 → ℝ) : leafDepthMetaconcept (starTree 1) none f = f 0 := by
  obtain ⟨ht, hb, hc, _⟩ := starTree_minimizes_leafDepthMetaconcept.{0} 1 le_rfl
    (fun _ => 0) (fun _ _ _ _ _ => le_rfl)
  obtain ⟨_, _, _, _, _, _, hone, _⟩ := leafDepthMetaconcept_spec (W := Unit)
    (starTree 1) none 1 ht hb le_rfl hc f
  exact hone rfl

example : (leafDepthSequence (starTree 2) none).length = 2 ∧
    0 ∉ leafDepthSequence (starTree 2) none := by
  obtain ⟨ht, hb, hc, _⟩ := starTree_minimizes_leafDepthMetaconcept.{0} 2 (by decide)
    (fun _ => 0) (fun _ _ _ _ _ => le_rfl)
  obtain ⟨_, hlen, hseq, _, _, _, _, _, hpos⟩ := leafDepthMetaconcept_spec (W := Unit)
    (starTree 2) none 2 ht hb (by decide) hc (fun _ => -1)
  refine ⟨hlen, ?_⟩
  rw [← Multiset.mem_coe, hseq]
  rintro h
  obtain ⟨x, hx, hzero⟩ := Multiset.mem_map.mp h
  exact Nat.ne_of_gt (hpos le_rfl x hx) hzero

end LeafDepthSequenceTest
