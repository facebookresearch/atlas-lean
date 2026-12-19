/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.StdSimplexHomology
import Mathlib.Algebra.Category.Grp.Abelian

open CategoryTheory Limits Opposite Simplicial SSet
open scoped Simplicial

noncomputable section

-- Every marked vertex of the 5-simplex gives exactly the same H₀ class as the first one;
-- the augmentation is monic because this simplex is connected.
example (R : AddCommGrpCat.{0}) (v : (Δ[5] : SSet.{0}) _⦋0⦌) :
    let X : SSet.{0} := Δ[5]
    let cls := fun a : X _⦋0⦌ => (X.chainComplex R).liftCycles (X.ιChainComplex a) 0
      (by simp) (by simp) ≫ (X.chainComplex R).homologyπ 0
    cls v = cls (stdSimplex.obj₀Equiv.symm 0) := by
  intro X cls
  apply (cancel_mono (X.homology₀ε R)).mp
  simp [cls]

-- A nonzero-dimensional simplex can have many ordinary top chains but has no positive
-- homology, even in its own dimension.
example (R : AddCommGrpCat.{0}) : IsZero ((Δ[4] : SSet.{0}).homology R 4) :=
  stdSimplex.isZero_homology_succ R 4 3
