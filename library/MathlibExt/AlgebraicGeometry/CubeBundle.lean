/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.DivisorDynamics
public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.FractionLines
public import MathlibExt.AlgebraicGeometry.LineBundleTensor
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The cube bundle of a line bundle

In `Over S`, the tensor product is the fibre product over `S`. Multiplication of maps to
the group object represents addition on the group scheme.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace MathlibExt.AlgebraicGeometry

open CoherentCurveLinearSeries ProjectiveLineSystems SchemeModulesTensor

universe u

/-- **The cube bundle.** For a commutative group scheme `A` over a scheme `S` and a line
bundle `L` on `A`, take the triple fibre product over `S`. For each nonempty subset `I` of
the three indices let $m_I$ be the sum of the corresponding projections. In Moret-Bailly's
convention the cube bundle is the tensor product of the seven pullbacks $m_I^*L$, replacing
each of the three pairwise pullbacks by its dual, the internal Hom into the structure sheaf.

Source: [L. Moret-Bailly, *Pinceaux de variétés abéliennes* (Chapter I, §2.1, (2.1.1),
p. 14)][moretbailly1985pinceaux]. -/
def cubeBundle {S : Scheme.{u}} (A : Over S) [GrpObj A] [IsCommMonObj A]
    (L : LineBundle A.left) : LineBundle ((A ⊗ A) ⊗ A).left :=
  let X := (A ⊗ A) ⊗ A
  let p₁ : X ⟶ A := fst (A ⊗ A) A ≫ fst A A
  let p₂ : X ⟶ A := fst (A ⊗ A) A ≫ snd A A
  let p₃ : X ⟶ A := snd (A ⊗ A) A
  let pull (m : X ⟶ A) := DivisorDynamics.pullbackLine m.left L
  let dual (M : LineBundle X.left) : LineBundle X.left :=
    ⟨FractionDescent.quotientModule M.val (structureModule X.left),
      FractionDescent.isLine_quotient M.property (isLineBundle_structureModule X.left)⟩
  let tensor (M N : LineBundle X.left) : LineBundle X.left :=
    ⟨moduleTensor X.left M.val N.val, M.property.moduleTensor N.property⟩
  tensor (tensor (tensor (pull p₁) (pull p₂)) (tensor (pull p₃) (pull (p₁ * p₂ * p₃))))
    (tensor (dual (pull (p₁ * p₂))) (tensor (dual (pull (p₁ * p₃))) (dual (pull (p₂ * p₃)))))

end MathlibExt.AlgebraicGeometry
