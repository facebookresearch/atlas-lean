/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.DCJIndelRecombinations

/-! # Tests for the indel-potential and the deducting recombinations -/

namespace DomainsTest.Biology.ComputationalBiology.DCJIndelRecombinations

open Domains.Biology.ComputationalBiology.DCJIndelRecombinations

/-! ## Indel-potential -/

-- `0` for no run and `⌈(r + 1) / 2⌉` for `r ≥ 1` runs.
example : (List.range 8).map indelPotentialOfRuns = [0, 1, 2, 2, 3, 3, 4, 4] := by decide

-- Figure 2 of the source: a `BB`-path with four runs has indel-potential three.
example : indelPotentialOfRuns 4 = 3 := by decide

/-! ## Table 3 -/

-- Table 3 lists 32 groups: 1, 2, 8, 13, 2 and 6 in the six families.
example : table3.length = 32 := by decide

example : [Family.P, .Q, .T, .S, .M, .N].map (fun f => (table3.filter (·.family = f)).length) =
    [1, 2, 8, 13, 2, 6] := by decide

-- Groups of `𝒫` and `𝒮` have two sources, those of `𝒬` and `ℳ` four, those of `𝒯` and `𝒩`
-- three.
example : table3.all fun g => g.sources.length = match g.family with
    | .P | .S => 2
    | .Q | .M => 4
    | .T | .N => 3 := by decide

/-- `w` paths of type `AA𝒜ℬ`, `wb` of type `AA𝒜`, `wu` of type `AAℬ`, `m` of type `BB𝒜ℬ`, `mb` of
type `BB𝒜`, `mu` of type `BBℬ`, `z` of type `AB𝒜ℬ` and `n` of type `ABℬ𝒜`. -/
def paths (w wb wu m mb mu z n : ℕ) : PathType → ℕ
  | .aaAB => w
  | .aaA => wb
  | .aaB => wu
  | .bbAB => m
  | .bbA => mb
  | .bbB => mu
  | .abAB => z
  | .abBA => n

/-! ## Copies of one group -/

-- `WWM̄M̲` (two `AA𝒜ℬ`, one `BB𝒜`, one `BBℬ`) fits twice into five `AA𝒜ℬ`, three `BB𝒜` and two
-- `BBℬ` paths.
example : (⟨.Q, [.aaAB, .aaAB, .bbA, .bbB]⟩ : RecombinationGroup).maxCopies
    (paths 5 0 0 0 3 2 0 0) = 2 := by decide

-- A group whose sources are missing fits no time.
example : (⟨.P, [.aaAB, .bbAB]⟩ : RecombinationGroup).maxCopies (paths 4 0 0 0 0 0 0 0) = 0 := by
  decide

-- The greedy application consumes the paths: after `WM` uses the one `BB𝒜ℬ`, `WW` uses two of
-- the three `AA𝒜ℬ` left and nothing is left for the second `WW`.
example : greedyCopies [⟨.P, [.aaAB, .bbAB]⟩, ⟨.S, [.aaAB, .aaAB]⟩, ⟨.S, [.aaAB, .aaAB]⟩]
    (paths 4 0 0 1 0 0 0 0) = [1, 1, 0] := by decide

/-! ## Deductions -/

-- No path, no deduction; nor for paths of types that no group pairs on their own.
example : deduction (paths 0 0 0 0 0 0 0 0) = 0 := by decide

example : deduction (paths 0 5 0 0 0 0 0 0) = 0 := by decide

example : deduction (paths 0 0 0 0 0 4 0 0) = 0 := by decide

-- Figure 3 of the source: an `AA𝒜ℬ`-path and a `BB𝒜ℬ`-path, one group `WM` of `𝒫`.
example : familyCount (paths 1 0 0 1 0 0 0 0) .P = 1 ∧ deduction (paths 1 0 0 1 0 0 0 0) = 2 := by
  decide

-- Figure 4 of the source: two `AA𝒜ℬ`-paths, a `BB𝒜`-path and a `BBℬ`-path, one group `WWM̄M̲`
-- of `𝒬`, deduction three.
example : familyCount (paths 2 0 0 0 1 1 0 0) .Q = 1 ∧ deduction (paths 2 0 0 0 1 1 0 0) = 3 := by
  decide

-- One group of each of `𝒯` (`WZM̄`), `𝒮` (`ZN`), `ℳ` (`ZZW̲M̄`) and `𝒩` (`NNW̄`).
example : familyCount (paths 1 0 0 0 1 0 1 0) .T = 1 ∧ deduction (paths 1 0 0 0 1 0 1 0) = 2 := by
  decide

example : familyCount (paths 0 0 0 0 0 0 1 1) .S = 1 ∧ deduction (paths 0 0 0 0 0 0 1 1) = 1 := by
  decide

example : familyCount (paths 0 0 1 0 1 0 2 0) .M = 1 ∧ deduction (paths 0 0 1 0 1 0 2 0) = 2 := by
  decide

example : familyCount (paths 0 1 0 0 0 0 0 2) .N = 1 ∧ deduction (paths 0 1 0 0 0 0 0 2) = 1 := by
  decide

-- `MM`, the last group of `𝒮`, which the source prints as `S`: two `BB𝒜ℬ`-paths and nothing else.
example : familyCount (paths 0 0 0 2 0 0 0 0) .S = 1 ∧ deduction (paths 0 0 0 2 0 0 0 0) = 1 := by
  decide

-- The families in the table's order: `WM` first, then `WW` on the two `AA𝒜ℬ`-paths left.
example : familyCount (paths 3 0 0 1 0 0 0 0) .P = 1 ∧ familyCount (paths 3 0 0 1 0 0 0 0) .S = 1 ∧
    deduction (paths 3 0 0 1 0 0 0 0) = 3 := by decide

-- One path of each type: `WM` (`𝒫`), then `ZN`, `W̄M̄` and `W̲M̲` (`𝒮`).
example : [Family.P, .Q, .T, .S, .M, .N].map (familyCount (paths 1 1 1 1 1 1 1 1)) =
    [1, 0, 0, 3, 0, 0] ∧ deduction (paths 1 1 1 1 1 1 1 1) = 5 := by decide

-- Several families at once: `WM`, then `WWM̄M̲`, `WZM̄`, and three groups of `𝒮`.
example : [Family.P, .Q, .T, .S, .M, .N].map (familyCount (paths 4 2 1 1 3 2 3 1)) =
    [1, 1, 1, 3, 0, 0] ∧ deduction (paths 4 2 1 1 3 2 3 1) = 10 := by decide

end DomainsTest.Biology.ComputationalBiology.DCJIndelRecombinations
