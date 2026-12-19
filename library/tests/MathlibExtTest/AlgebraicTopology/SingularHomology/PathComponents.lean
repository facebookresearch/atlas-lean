/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.PathComponents

/-!
# Tests for the splitting of singular homology over path components
-/

open CategoryTheory Limits AlgebraicTopology

-- Each path component, as a subspace, is path-connected.
example (X : TopCat.{0}) (c : ZerothHomotopy X) :
    PathConnectedSpace (TopCat.pathComponentSubspace X c) :=
  inferInstance

-- The integral splitting, as an isomorphism of abelian groups.
noncomputable example (X : TopCat.{0}) (n : ℕ) :
    (∐ fun c : ZerothHomotopy X =>
        (singularHomologyℤFunctor n).obj (TopCat.pathComponentSubspace X c)) ≅
      (singularHomologyℤFunctor n).obj X :=
  haveI := isIso_sigmaDesc_singularHomologyℤ_pathComponents X n
  asIso (Sigma.desc fun c : ZerothHomotopy X =>
    (singularHomologyℤFunctor n).map (TopCat.pathComponentι X c))

-- The components of the splitting isomorphism are the maps induced by the inclusions.
example (X : TopCat.{0}) (R : AddCommGrpCat.{0}) (n : ℕ) (c : ZerothHomotopy X) :
    Sigma.ι _ c ≫ (singularHomologyPathComponentsIso X R n).hom =
      ((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).map
        (TopCat.pathComponentι X c) := by
  simp
