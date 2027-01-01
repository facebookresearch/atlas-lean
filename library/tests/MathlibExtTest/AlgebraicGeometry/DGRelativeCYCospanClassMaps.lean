/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGRelativeCYCospanClassMaps

/-!
# Tests for class maps of a relative Calabi–Yau cospan
-/

open CategoryTheory Limits MonoidalCategory
open MathlibExt.CategoryTheory.DGRelativeCYCospanGluing
open MathlibExt.CategoryTheory.DGRelativeCYDiagramLedger
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open MathlibExt.CategoryTheory.DGCalabiYauMapModels
open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.RelativeCyclicGluing
open WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted

universe u
variable {k : Type u} [Field k] {P : Cospan (k := k)} {S : NegativeTraceSystem k}
  {n : ℤ} {D : ModuleData P S n} (T : CyclicData D)
  (a : CyclicData.Compatible (P := P) (S := S) (n := n))

-- The output map belongs to the full glued class and the given outer cones.
noncomputable example : RelativeCYMapModel D.outer n (T.outerClass a) D.outerCone :=
  (relative_cy_cospan_class_maps k P S n D T a).outer

-- The rightmost module map and primitive both negate in the conversion.
example :
    let m := relative_cy_cospan_class_maps k P S n D T a
    m.rightNegation.negated.right = negatedModuleMap m.right.right ∧
      m.rightNegation.negated.nullhomotopy = -m.right.nullhomotopy := by
  let m := relative_cy_cospan_class_maps k P S n D T a
  exact ⟨m.rightNegation.right_eq, m.rightNegation.nullhomotopy_eq⟩

-- The B coefficient uses the negative of the second projection on X.
example (v : ((𝟙_ (MathlibExt.CategoryTheory.DGModelContracts.Cochains k))⟦n⟧).X (-n)) :
    D.DB.evaluation.comparison.f (1 - n) (D.DB.projection.map.f (1 - n)
      (-((biprod.snd : (S.negative P.A).complex ⊞ (S.negative P.B).complex ⟶
        (S.negative P.B).complex).f (1 - n)
        ((CochainComplex.mappingCone.fst (biprod.desc (S.map P.e).map (S.map P.f).map)).val.v
          (-n) (1 - n) (by omega)
          ((sourceProjectionX (S.map P.e).map (S.map P.f).map (S.map P.g).map
            (S.map P.h).map).f (-n) (a.f (-n) v)))))) =
      shiftedUnitScalar k n v • (relative_cy_cospan_class_maps k P S n D T a).boundaryB.graded :=
  (relative_cy_cospan_class_maps k P S n D T a).boundaryB.normalized v
