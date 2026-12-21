/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CellularHomology.SkeletalChains

/-! # Tests for the skeletal differential, unreduced zero-chains, and cellular maps -/

open AlgebraicTopology CategoryTheory Limits Topology Set

-- The two vertices contribute separately; no vertex is lost to a reduced convention.
noncomputable example (G : AddCommGrpCat.{0}) :
    (cellularSkeletalChainComplex (TopCat.of Bool) G).X 0 ≅ ∐ fun _ : Bool => G :=
  cellularSkeletalZeroIso (TopCat.of Bool) G ≪≫
    (sigmaConst.obj G).mapIso (Equiv.Set.univ Bool).toIso

universe u

variable (X : TopCat.{u}) [T2Space X] [CWComplex (univ : Set X)] (G : AddCommGrpCat.{u})

-- The first two nontrivial boundary degrees fit together, even at the bottom of the complex.
example : (cellularSkeletalChainComplex X G).d 2 1 ≫ cellularSkeletalBoundary X G 0 = 0 := by
  rw [cellularSkeletalChainComplex_d]
  exact cellularSkeletalBoundary_comp X G 0

example : IsZero ((relativeSingularHomologyFunctor _ G 1).obj (cellularSkeletonPair X 0)) :=
  isZero_cellularSkeletonPair_zero_succ X G 0

-- A cellular map acts by the actual induced map on the homology of the 1- and 0-skeleton pair.
example {Y : TopCat.{u}} [T2Space Y] [CWComplex (univ : Set Y)] (f : X ⟶ Y)
    (hf : ∀ k : ℕ, MapsTo f (CWComplex.skeletonLT (univ : Set X) k : Set X)
      (CWComplex.skeletonLT (univ : Set Y) k : Set Y)) :
    (cellularSkeletalChainMap G f hf).f 1 =
      (relativeSingularHomologyFunctor _ G 1).map (cellularSkeletonPairMap f hf 1) :=
  cellularSkeletalChainMap_f G f hf 1
