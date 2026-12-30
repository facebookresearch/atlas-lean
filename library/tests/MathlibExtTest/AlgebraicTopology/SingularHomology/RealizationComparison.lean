/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.RealizationComparison
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Tests for the comparison of simplicial and singular chains

The comparison is found by instance search, applies to spheres and to empty simplicial sets, and
gives isomorphisms on homology.
-/

open CategoryTheory Simplicial SSet

universe u

namespace MathlibExtTest.RealizationComparison

variable (G : AddCommGrpCat.{u})

example (n : ℕ) : QuasiIso (realizationComparison G (∂Δ[n] : SSet.{u})) := inferInstance

example (X : SSet.{u}) : QuasiIso (realizationComparison G ((⊥ : X.Subcomplex) : SSet.{u})) :=
  inferInstance

/-- Simplicial homology is the singular homology of the realization. -/
noncomputable example (X : SSet.{u}) (n : ℕ) : X.homology G n ≅
    ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{u} n).obj G).obj |X| :=
  isoOfQuasiIsoAt (realizationComparison G X) n

end MathlibExtTest.RealizationComparison
