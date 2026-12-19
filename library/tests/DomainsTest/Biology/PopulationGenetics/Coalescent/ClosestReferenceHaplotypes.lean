/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.PopulationGenetics.Coalescent.ClosestReferenceHaplotypes

open Domains.Biology.PopulationGenetics.Coalescent.ClosestReferenceHaplotypes
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MeasureTheory

-- The single reference is both the only possible partner and the endpoint.
example : (randomJoining 2).real {h | closestCount 1 h = 1} = 1 := by
  rw [randomJoining_closestCount (by decide : 1 ≤ 1)]
  norm_num [mass]

example : (∫ h, (closestCount 1 h : ℝ) ∂randomJoining 2) = 1 := by
  rw [integral_closestCount (by decide : 1 ≤ 1)]
  norm_num

-- The same count has different masses as an endpoint and in the interior.
example : (randomJoining 3).real {h | closestCount 2 h = 2} = 1 / 3 := by
  rw [randomJoining_closestCount (by decide : 1 ≤ 2)]
  norm_num [mass]

example : (randomJoining 4).real {h | closestCount 3 h = 2} = 1 / 6 := by
  rw [randomJoining_closestCount (by decide : 1 ≤ 3)]
  norm_num [mass]

example : mass 3 0 = 0 ∧ mass 3 4 = 0 := by norm_num [mass]

-- A three-leaf history first joins the two references, then joins the target to both.
private def joinReferences : RankedHistory 3 := fun i =>
  if hi : i.val = 0 then
    ⟨{⟨1, by omega⟩, ⟨2, by omega⟩}, by rw [Finset.card_pair]; simp [Fin.ext_iff]⟩
  else ⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, by rw [Finset.card_pair]; simp [Fin.ext_iff]⟩

-- Even when the target waits for a reference merger, it can then meet a different,
-- still-singleton reference. Lower-index relabeling matters here: merging 1 and 2
-- leaves the old leaf 3 at position 2, not at position 1.
private def skipMergedPair : RankedHistory 4 := fun i =>
  if hi : i.val = 0 then
    ⟨{⟨1, by omega⟩, ⟨2, by omega⟩}, by rw [Finset.card_pair]; simp [Fin.ext_iff]⟩
  else if hj : i.val = 1 then
    ⟨{⟨0, by omega⟩, ⟨2, by omega⟩}, by rw [Finset.card_pair]; simp [Fin.ext_iff]⟩
  else ⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, by rw [Finset.card_pair]; simp [Fin.ext_iff]⟩

example : closestCount 2 joinReferences = 2 := by decide
example : closestCount 3 skipMergedPair = 1 := by decide
