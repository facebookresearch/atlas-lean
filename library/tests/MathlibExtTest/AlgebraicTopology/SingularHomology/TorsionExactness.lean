/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.TorsionExactness

/-! Composite and degenerate powers in the same family of actual cylinder pairs. -/

noncomputable section
open CategoryTheory AlgebraicTopology HomologyTorsionDefect Function
namespace HomologyTorsionDefectTest
local notation "Z" => (AddCommGrpCat.of ℤ)
private abbrev H := (singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z
private abbrev R := relativeSingularHomologyFunctor AddCommGrpCat.{0} Z 1

-- The target circle with coordinate −1 maps to 11 modulo 12, independent of our
-- choice of generator. This checks the quotient map itself, not just group orders.
example : relative 12 (singularHomologyPairQuotientMap AddCommGrpCat Z (pair 12) 1
    (H.map (TopCat.ofHom (MappingCylinder.target (power 12))) (circle.symm (-1)))) = 11 := by
  rw [target_class, circle.apply_symm_apply]; decide

-- Both defect groups have *elements of order twelve*, not just nonzero 2- or 3-torsion.
example : let e := defects 12 (by decide)
    addOrderOf (e.1.symm 1) = 12 ∧ addOrderOf (e.2.symm 1) = 12 := by
  intro e; rw [e.1.symm.addOrderOf_eq, e.2.symm.addOrderOf_eq, ZMod.addOrderOf_one]; trivial

-- The zero power leaves a free relative first group; power one makes it vanish.
example : Infinite (R.obj (pair 0)) := (relative 0).symm.toEquiv.infinite_iff.mp inferInstance
example : Subsingleton (R.obj (pair 1)) := (relative 1).injective.subsingleton

-- Same pair, two different terms losing exactness.
example (n : ℕ) (h : 2 ≤ n) :
    ¬ Exact (onTorsion (singularHomologyPairQuotientMap AddCommGrpCat Z (pair n) 1).hom)
      (onTorsion ((relativeSingularBoundary AddCommGrpCat Z 0).app (pair n)).hom) ∧
    ¬ Exact (modTorsion (H.map (pair n).map).hom)
      (modTorsion (singularHomologyPairQuotientMap AddCommGrpCat Z (pair n) 1).hom) :=
  ⟨torsion_failure n h, mod_failure n h⟩

end HomologyTorsionDefectTest
