/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarTorsionSnakeInput

/-!
# Original-row naturality of scalar torsion boundaries

A morphism α : R → T of short exact rows commutes with scalar
multiplication. Its native kernel and cokernel maps make a morphism between the
scalar snake inputs. The induced six-term map and the connecting boundary are
therefore natural, with no separately supplied comparison or outcome square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex.ScalarTorsion

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {R T U : ShortComplex C} (hR : R.ShortExact) (hT : T.ShortExact)
  (hU : U.ShortExact) (n : ℤ)

/-- An original row map commutes with the scalar endomorphisms in all slots. -/
theorem scalarHom_naturality (α : R ⟶ T) : scalarHom R n ≫ α = α ≫ scalarHom T n := by
  apply ShortComplex.Hom.ext <;>
    simp [scalarHom, Preadditive.zsmul_comp, Preadditive.comp_zsmul]

/-- The original α induces the native scalar-kernel row map. -/
def torsionRowMap (α : R ⟶ T) : torsionRow R n ⟶ torsionRow T n :=
  kernel.map (scalarHom R n) (scalarHom T n) α α (scalarHom_naturality n α)

/-- The same original α induces the native mod-scalar cokernel row map. -/
def quotientRowMap (α : R ⟶ T) : quotientRow R n ⟶ quotientRow T n :=
  cokernel.map (scalarHom R n) (scalarHom T n) α α (scalarHom_naturality n α)

/-- The torsion-row map retains the kernel inclusion square. -/
@[reassoc]
theorem torsionRowMap_ι (α : R ⟶ T) :
    torsionRowMap n α ≫ kernel.ι (scalarHom T n) = kernel.ι (scalarHom R n) ≫ α :=
  kernel.lift_ι _ _ _

/-- The quotient-row map retains the cokernel projection square. -/
@[reassoc]
theorem quotientRowMap_π (α : R ⟶ T) :
    cokernel.π (scalarHom R n) ≫ quotientRowMap n α = α ≫ cokernel.π (scalarHom T n) :=
  cokernel.π_desc _ _ _

/-- The identity original map acts identically on scalar torsion rows. -/
@[simp]
theorem torsionRowMap_id : torsionRowMap n (𝟙 R) = 𝟙 (torsionRow R n) := by
  exact kernel.map_id _ _ _

/-- The identity original map acts identically on mod-scalar rows. -/
@[simp]
theorem quotientRowMap_id : quotientRowMap n (𝟙 R) = 𝟙 (quotientRow R n) := by
  exact cokernel.map_id _ _ _

/-- The scalar-kernel row maps retain original-row composition order. -/
theorem torsionRowMap_comp (α : R ⟶ T) (β : T ⟶ U) :
    torsionRowMap n α ≫ torsionRowMap n β = torsionRowMap n (α ≫ β) := by
  apply (cancel_mono (kernel.ι (scalarHom U n))).1
  rw [Category.assoc, torsionRowMap_ι, ← Category.assoc, torsionRowMap_ι,
    Category.assoc, torsionRowMap_ι]

/-- The scalar-cokernel row maps retain the same original-row composition order. -/
theorem quotientRowMap_comp (α : R ⟶ T) (β : T ⟶ U) :
    quotientRowMap n α ≫ quotientRowMap n β = quotientRowMap n (α ≫ β) := by
  apply (cancel_epi (cokernel.π (scalarHom R n))).1
  rw [← Category.assoc, quotientRowMap_π, Category.assoc, quotientRowMap_π,
    quotientRowMap_π, Category.assoc]

/-- The original row map gives a morphism of its canonical scalar snake inputs. -/
def snakeInputMap (α : R ⟶ T) : snakeInput R hR n ⟶ snakeInput T hT n where
  f₀ := torsionRowMap n α
  f₁ := α
  f₂ := α
  f₃ := quotientRowMap n α
  comm₀₁ := torsionRowMap_ι n α
  comm₁₂ := (scalarHom_naturality n α).symm
  comm₂₃ := (quotientRowMap_π n α).symm

/-- The scalar boundary retains the original map on torsion and quotient slots. -/
@[reassoc]
theorem boundary_naturality (α : R ⟶ T) :
    (torsionRowMap n α).τ₃ ≫ boundary T hT n =
      boundary R hR n ≫ (quotientRowMap n α).τ₁ := by
  exact (ShortComplex.SnakeInput.naturality_δ (snakeInputMap hR hT n α)).symm

/-- The native six-term sequence maps are induced by the original α. -/
def scalarSequenceMap (α : R ⟶ T) :
    (snakeInput R hR n).composableArrows ⟶ (snakeInput T hT n).composableArrows :=
  (ShortComplex.SnakeInput.composableArrowsFunctor C).map (snakeInputMap hR hT n α)

end CategoryTheory.ShortComplex.ScalarTorsion
