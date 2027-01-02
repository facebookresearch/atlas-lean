/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOnePostcompNaturality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Signed postcomposition on an integer tower

On the tower of integer modules with bonding map multiplication by `-3`,
the negation natural transformation gives the signed product readout.
The comparison on the cokernels carries the same map through the quotient.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace SequentialLimOnePostcompNaturalityTests

abbrev C := ModuleCat ℤ
abbrev Z : C := ModuleCat.of ℤ ℤ
abbrev I : C ⥤ C := 𝟭 C

def bonding : Z ⟶ Z := ModuleCat.ofHom ((-3 : ℤ) • LinearMap.id)

abbrev tower : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun _ ↦ Z) (fun _ ↦ bonding)

abbrev postcomposedTower : ℕᵒᵖ ⥤ C := tower ⋙ I

def negate : I ⟶ I where
  app X := -(𝟙 X)
  naturality X Y f := by
    change f ≫ (-(𝟙 Y)) = (-(𝟙 X)) ≫ f
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id, Category.id_comp]

abbrev P : C := sequentialProduct tower
abbrev Q : C := sequentialProduct postcomposedTower
abbrev L : C := sequentialLimOne tower
abbrev L' : C := sequentialLimOne postcomposedTower

def seed : Z ⟶ P := Pi.lift (fun _ ↦ 𝟙 Z)
def originalProjection : P ⟶ Z := Pi.π (fun n : ℕ ↦ tower.obj (op n)) 0
def postcomposedProjection : Q ⟶ Z := Pi.π (fun n : ℕ ↦ postcomposedTower.obj (op n)) 0

abbrev productComparison : P ≅ Q := sequentialProductFunctorIso I tower
abbrev cokernelComparison : L ≅ L' := sequentialLimOnePostcompIso I tower

theorem integerBonding_readout :
    (tower.map (homOfLE (Nat.le_succ 0)).op : Z ⟶ Z) (1 : ℤ) = (-3 : ℤ) := by
  have h : (tower.map (homOfLE (Nat.le_succ 0)).op : Z ⟶ Z) = bonding :=
    Functor.ofOpSequence_map_homOfLE_succ (X := fun _ ↦ Z) (fun _ ↦ bonding) 0
  exact (ConcreteCategory.congr_hom h (1 : ℤ)).trans rfl

theorem negativePostcomp_product_readout :
    (seed ≫ (negate.app P ≫ productComparison.hom) ≫ postcomposedProjection)
      (1 : ℤ) = (-1 : ℤ) := by
  let b : Q ⟶ Q := sequentialProductMap (Functor.whiskerLeft tower negate)
  have hNaturality : negate.app P ≫ productComparison.hom = productComparison.hom ≫ b :=
    sequentialProductFunctorIso_naturality_functor tower negate
  have hMap : b ≫ postcomposedProjection = postcomposedProjection ≫ negate.app Z :=
    sequentialProductMap_π (Functor.whiskerLeft tower negate) 0
  have hComparison : productComparison.hom ≫ postcomposedProjection = originalProjection :=
    sequentialProductFunctorIso_hom_π I tower 0
  have hSeed : seed ≫ originalProjection = 𝟙 Z := Pi.lift_comp_π _ 0
  have hAfter : (productComparison.hom ≫ b) ≫ postcomposedProjection =
      originalProjection ≫ negate.app Z :=
    (Category.assoc productComparison.hom b postcomposedProjection).trans
      ((congrArg (fun f : Q ⟶ Z ↦ productComparison.hom ≫ f) hMap).trans
        ((Category.assoc productComparison.hom postcomposedProjection (negate.app Z)).symm.trans
          (congrArg (fun f : P ⟶ Z ↦ f ≫ negate.app Z) hComparison)))
  have hProject : (negate.app P ≫ productComparison.hom) ≫ postcomposedProjection =
      originalProjection ≫ negate.app Z :=
    (congrArg (fun f : P ⟶ Q ↦ f ≫ postcomposedProjection) hNaturality).trans hAfter
  have hResult : seed ≫ (negate.app P ≫ productComparison.hom) ≫ postcomposedProjection =
      negate.app Z :=
    (congrArg (fun f : P ⟶ Z ↦ seed ≫ f) hProject).trans
      ((Category.assoc seed originalProjection (negate.app Z)).symm.trans
        ((congrArg (fun f : Z ⟶ Z ↦ f ≫ negate.app Z) hSeed).trans
          (Category.id_comp (negate.app Z))))
  have hNegative : (negate.app Z) (1 : ℤ) = (-1 : ℤ) := by
    change ((-(𝟙 Z)) : Z ⟶ Z).hom (1 : ℤ) = (-1 : ℤ)
    simp only [ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_id, LinearMap.id_apply]
  exact (ConcreteCategory.congr_hom hResult (1 : ℤ)).trans hNegative

theorem negativePostcomp_cokernel :
    seed ≫ sequentialLimOneπ tower ≫ negate.app L ≫ cokernelComparison.hom =
      seed ≫ productComparison.hom ≫ sequentialLimOneπ postcomposedTower ≫
        sequentialLimOneMap (Functor.whiskerLeft tower negate) := by
  let q : P ⟶ L := sequentialLimOneπ tower
  let p : Q ⟶ L' := sequentialLimOneπ postcomposedTower
  let b : L' ⟶ L' := sequentialLimOneMap (Functor.whiskerLeft tower negate)
  have hNaturality : negate.app L ≫ cokernelComparison.hom = cokernelComparison.hom ≫ b :=
    sequentialLimOnePostcompIso_hom_naturality tower negate
  have hQuotient : q ≫ cokernelComparison.hom = productComparison.hom ≫ p :=
    map_sequentialLimOneπ_postcompIso_hom I tower
  exact (congrArg (fun f : L ⟶ L' ↦ seed ≫ q ≫ f) hNaturality).trans
    (congrArg (fun f : P ⟶ L' ↦ seed ≫ f)
      ((Category.assoc q cokernelComparison.hom b).symm.trans
        ((congrArg (fun f : P ⟶ L' ↦ f ≫ b) hQuotient).trans
          (Category.assoc productComparison.hom p b))))

end SequentialLimOnePostcompNaturalityTests
