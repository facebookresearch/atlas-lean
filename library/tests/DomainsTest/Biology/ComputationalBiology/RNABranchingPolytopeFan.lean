/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.RNABranchingPolytopeFan
import Mathlib.Tactic.NormNum

/-! # Tests for the RNA branching polytope and its normal fan -/

namespace DomainsTest.Biology.ComputationalBiology.RNABranchingPolytopeFan

open Domains.Biology.ComputationalBiology.RNABranchingPolytope
open WantedExt.Biology.RNABranchingPolytopeWanted

/-- The fourth facet normal for `n = 5`. -/
example : normals 5 3 = (1, -4, -3) := by norm_num [normals]

/-- For odd `n`, only the first four facet indices are used. -/
example : facetIndices 7 = {0, 1, 2, 3} := by simp [facetIndices, Nat.even_iff]

/-- For `n = 7` the distinguished facet is the fourth facet. -/
example : distinguishedFacet 7 = facet 7 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨h, -⟩, -⟩ := branchingPolytope_description 7 (by norm_num)
  exact h

/-- For `n = 7` the relative interior of the distinguished facet has no lattice point. -/
example : latticePoints (intrinsicInterior ℝ (distinguishedFacet 7)) = ∅ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨-, h⟩, -⟩ := branchingPolytope_description 7 (by norm_num)
  exact h

/-- For `n = 7` the relative boundary of the polytope has `26` lattice points. -/
example : ((latticePoints (intrinsicFrontier ℝ (rnaPolytope 7))).ncard : ℚ) = 26 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := branchingPolytope_description 7 (by norm_num)
  rw [(h ⟨3, rfl⟩).2.2.1]
  norm_num

/-- For `n = 7` there are `catalan 3 = 5` trees at the minimal-branching vertex. -/
example : {t ∈ trees 7 | countVector t = oddVertices 7 0}.ncard = 5 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    branchingPolytope_description 7 (by norm_num)
  rw [(h ⟨3, rfl⟩).2.2, show (7 - 1) / 2 = 3 by norm_num, catalan_three]

end DomainsTest.Biology.ComputationalBiology.RNABranchingPolytopeFan
