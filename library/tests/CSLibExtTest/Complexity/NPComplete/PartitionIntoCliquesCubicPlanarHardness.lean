/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness.Emit

/-!
# Tests of the reduction to clique partition on cubic planar graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness

open MetaMathlibExt.Complexity.NPComplete
open PartitionIntoCliquesCubicPlanar PartitionIntoCliquesCubicPlanar.Hardness
open DominatingSetPartialGrid.PadDense (padDense)
open MetaMathlibExt.BitstringEncoding (bitEncode)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    partitionIntoCliquesCubicPlanarDec :=
  satDec_polyManyOneRed_partitionIntoCliquesCubicPlanar

-- An unterminated dense clause disappears. A terminated empty clause, in contrast,
-- gives a full row of false entries, so it cannot be satisfied.
example : padDense [true, false, true] = [] := by decide
example : padDense [false, false] = [true, false, true, false, false, false] := by decide

example : ¬Accepts 1 1 [false, false] := by
  change ¬Accepts ([[]] : Cslib.Complexity.DenseSAT.CNF).length 1
    (DominatingSetPartialGrid.Construction.paddedBits 1 [[]])
  rw [accepts_iff (φ := [[]]) (n := 1) (by decide) (by decide) (by simp)]
  simp [Cslib.Complexity.DenseSAT.cnfSat, Cslib.Complexity.DenseSAT.clauseSat]

-- Opposite units cannot both use the same top polarity pair.
example : ¬Accepts 2 1 [true, false, false, true] := by
  let φ : Cslib.Complexity.DenseSAT.CNF := [[some true], [some false]]
  have h := accepts_iff (φ := φ) (n := 1) (by decide) (by decide) (by simp [φ])
  change ¬Accepts φ.length 1 (DominatingSetPartialGrid.Construction.paddedBits 1 φ)
  rw [h]
  rintro ⟨a, ha⟩
  have unit (b : Bool) (hb : [some b] ∈ φ) : a[0]? = some b := by
    obtain ⟨j, c, hj, hc⟩ := ha _ hb
    cases j <;> simp at hj
    exact hj ▸ hc
  have h1 := unit true (by simp [φ])
  have h2 := unit false (by simp [φ])
  simp [h1] at h2

-- The empty dense formula maps to the complete graph of order four with budget one.
example : partitionIntoCliquesCubicPlanarDec (bitEncode yes) = true := by
  classical
  rw [partitionIntoCliquesCubicPlanarDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq]
  exact yes_spec

end CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness
