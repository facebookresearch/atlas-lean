/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterAlderDegenerate

open MetaMathlibExt

-- Apply the public theorem at the least odd gap and the least positive perimeter.
example : perimeterPMResidueCount 1 2 1 ≤ perimeterDistinctCount 1 2 1 :=
  perimeterPMResidueCount_le_perimeterDistinctCount_of_odd (d := 1) (n := 1)
    (hn := by decide) (hd := by decide)

-- The generalized theorem applies at perimeter zero with only the odd-gap premise.
example {d : ℕ} (hd : d % 2 = 1) :
    perimeterPMResidueCount d ((d + 3) / 2) 0 ≤ perimeterDistinctCount d ((d + 3) / 2) 0 :=
  perimeterPMResidueCount_le_perimeterDistinctCount_of_odd_all_perimeters
    (d := d) (n := 0) (hd := hd)

-- The empty partition does not enter either count at perimeter zero.
example : perimeterPMResidueCount 1 2 0 = 0 ∧ perimeterDistinctCount 1 2 0 = 0 := by
  decide

-- Keep the original positive-perimeter API, including both named proof arguments.
example {d n : ℕ} (hn : 0 < n) (hd : d % 2 = 1) :
    perimeterPMResidueCount d ((d + 3) / 2) n ≤ perimeterDistinctCount d ((d + 3) / 2) n :=
  perimeterPMResidueCount_le_perimeterDistinctCount_of_odd (d := d) (n := n) (hn := hn) (hd := hd)

-- The residues coincide: the single partition {2} is counted only once.
example : perimeterPMResidueCount 1 2 2 = 1 ∧ perimeterDistinctCount 1 2 2 = 1 := by
  decide

-- At perimeter 4, {4} and {3, 2} are distinct, but only {2, 2, 2} meets the residue condition.
example : perimeterPMResidueCount 1 2 4 = 1 ∧ perimeterDistinctCount 1 2 4 = 2 := by
  decide
