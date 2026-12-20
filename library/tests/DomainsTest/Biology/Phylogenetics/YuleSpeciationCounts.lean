/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.YuleSpeciationCounts
import all Domains.Biology.Phylogenetics.YuleSplitHistoryDefs
import Mathlib.Tactic.NormNum

/-! # Four-tip checks for the conditioned Yule topology law -/

open Finset WantedExt.Biology.SpeciationCountsWanted

namespace DomainsTest.Biology.Phylogenetics.YuleSpeciationCounts

-- Independent enumeration of all six split histories and all twelve ordered distinct
-- pairs in each. Only eight of the 72 pairs share two events before the MRCA.
private def sharedMultiplicity (k : ℕ) : ℕ :=
  ∑ h : SplitHistory 4, ((univ : Finset (Fin 4 × Fin 4)).filter fun ij =>
    ij.1 ≠ ij.2 ∧ (commonEvents (lineage (yuleTree 4 h) ij.1.val)
      (lineage (yuleTree 4 h) ij.2.val)).dropLast.length = k).card

example : sharedMultiplicity 0 = 40 ∧ sharedMultiplicity 1 = 24 ∧ sharedMultiplicity 2 = 8 := by
  decide

-- Counts of unordered leaf-pair edge distances distinguish the comb and balanced histories.
example : totalArea 4 (yuleTree 4 (fun _ => 0)) = 19 ∧
    totalArea 4 (yuleTree 4 (fun e => if e.val = 2 then 2 else 0)) = 20 := by decide

-- At s=3/2, use the separate harmonic formula, not the ordinary formula with zero denominator.
example : pairExpectation 2 4 (fun a b => (3 / 2 : ℝ) ^ (commonEvents a b).dropLast.length) =
    47 / 36 := by
  have h := ((speciation_counts 2 (by norm_num)).2.2.2.2.1 4 (by decide)).2.2.1
  norm_num [harmonic] at h ⊢
  exact h

example : markExpectation 4 (1 / 3) (fun m =>
    tipExpectation 2 4 (fun a => (markedCount 4 m a : ℝ))) = 13 / 18 := by
  obtain ⟨_, mean, _, marks, _⟩ := (speciation_counts 2 (by norm_num)).2.2.2.1 4 (by decide)
  rw [marks (1 / 3) (by norm_num) (by norm_num), mean]
  norm_num [harmonic]

end DomainsTest.Biology.Phylogenetics.YuleSpeciationCounts
