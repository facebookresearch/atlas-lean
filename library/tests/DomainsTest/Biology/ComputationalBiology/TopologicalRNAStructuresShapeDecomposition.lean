/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresShapeDecomposition

/-!
# Tests for the RNA shape decomposition

Both decompositions count the four-vertex crossing at the sharp arc-length threshold `λ = r+1`.
The first additional coefficient vanishes when the same crossing cannot meet stack length two.
-/

namespace DomainsTest.Biology.ComputationalBiology.TopologicalRNAStructuresShapeDecomposition

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures MetaMathlibExt.HarerZagier
open WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted

private noncomputable abbrev e : Fin 2 →₀ ℕ := Finsupp.single 0 4 + Finsupp.single 1 2

private lemma coeff_crossing : MvPowerSeries.coeff e (genFun 1 2 1) = 1 := by
  rw [coeff_genFun]
  simp [e, show structureCount 1 2 1 4 2 = 1 by decide +kernel]

example : MvPowerSeries.coeff e (genFun 0 2 1 * (shapeSeries 1).subst (shapeArgument 2 1)) = 1 := by
  rw [← (genFun_shape_decomposition (g := 1) (lam := 2) (r := 1) (by decide) (by decide)
    (by decide) (by decide)).1, coeff_crossing]

example : MvPowerSeries.coeff e ((polyA 1 : MvPowerSeries (Fin 2) ℚ) *
    (polyB 2 1 : MvPowerSeries (Fin 2) ℚ)⁻¹ * (chordSeries 1).subst (chordArgument 2 1)) = 1 := by
  rw [← (genFun_shape_decomposition (g := 1) (lam := 2) (r := 1) (by decide) (by decide)
    (by decide) (by decide)).2, coeff_crossing]

example : MvPowerSeries.coeff e (genFun 0 3 2 * (shapeSeries 1).subst (shapeArgument 3 2)) = 0 := by
  rw [← (genFun_shape_decomposition (g := 1) (lam := 3) (r := 2) (by decide) (by decide)
    (by decide) (by decide)).1, coeff_genFun]
  simp [e, show structureCount 1 3 2 4 2 = 0 by decide +kernel]

end DomainsTest.Biology.ComputationalBiology.TopologicalRNAStructuresShapeDecomposition
