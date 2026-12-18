/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.ExpandingTreeSearch
import Mathlib.Tactic

open MathlibExt.GameTheory.ExpandingTreeSearch
open MathlibExt.GameTheory.ExpandingTreeSearch.Tree

namespace MathlibExtTest.GameTheory.ExpandingTreeSearch

private def len (k : ℕ) : {x : ℝ // 0 < x} := ⟨(k : ℝ) + 1, by positivity⟩
private abbrev leftArm := stem (len 1) (fork (arc (len 0)) (arc (len 3)))
private abbrev rightArm := arc (len 2)
private abbrev network := fork leftArm rightArm

-- The left arm is two edges deep. Its EBD mass is 7/10, but the search chooses it first
-- with probability 31/50. Replacing the mean depths by arm lengths would be wrong.
example : network.ebd.mean (Sum.elim (fun _ => 1) (fun _ => 0)) = 7 / 10 ∧
    (bias leftArm rightArm).val = 31 / 50 := by
  norm_num [network, leftArm, rightArm, len, ebd, Draw.mean, Draw.bind, bias, D, mass, depth]

private def interRank : network.Edge → ℕ
  | .inl none => 0
  | .inr () => 1
  | .inl (some (.inl ())) => 2
  | .inl (some (.inr ())) => 3

-- Search the left stem, switch to the right target, then finish the two left targets.
private def interleaved : network.Order := by
  refine ⟨interRank, ?_, ?_⟩
  · intro i j he
    rcases i with ((_ | (⟨⟩ | ⟨⟩)) | ⟨⟩) <;> rcases j with ((_ | (⟨⟩ | ⟨⟩)) | ⟨⟩) <;>
      first | rfl | cases he
  · refine ⟨⟨?_, trivial, trivial⟩, trivial⟩
    rintro (i | j)
    · change 0 < 2; decide
    · change 0 < 3; decide

private theorem inter_times :
    network.time interleaved (Sum.inl (Sum.inl ())) = 6 ∧
    network.time interleaved (Sum.inl (Sum.inr ())) = 10 ∧
    network.time interleaved (Sum.inr ()) = 5 := by
  norm_num [network, interleaved, interRank, leftArm, rightArm, time, spent, last, weight,
    edgeFintype, Fintype.sum_sum_type, Fintype.sum_option, len]

example : network.ebd.mean (network.time interleaved) = 397 / 50 ∧
    (network.mass + network.D) / 2 < network.ebd.mean (network.time interleaved) := by
  have he : network.ebd.mean (network.time interleaved) = 397 / 50 := by
    norm_num [network, leftArm, rightArm, ebd, Draw.mean, Draw.bind, mass, len,
      inter_times.1, inter_times.2.1, inter_times.2.2]
  refine ⟨he, ?_⟩
  rw [he]; norm_num [network, leftArm, rightArm, mass, D, ebd, depth, Draw.mean, Draw.bind, len]

-- Every leaf has the same payoff under the proposed lottery, not only the average leaf.
example (y : network.Leaf) : network.dfs.mean (fun q => network.time q y) = 367 / 50 := by
  rw [dfs_equalizes]
  norm_num [network, leftArm, rightArm, mass, D, ebd, depth, Draw.mean, Draw.bind, len]

#print axioms MathlibExt.GameTheory.ExpandingTreeSearch.Tree.saddle_value

end MathlibExtTest.GameTheory.ExpandingTreeSearch
