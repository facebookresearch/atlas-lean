/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Mixed distributive laws between a monad and a comonad

Let `T` be a monad and `G` a comonad on a category `C`. A mixed distributive law `Λ` of `T` over
`G` is a natural transformation `G ⋙ T ⟶ T ⋙ G`, with components `Λ_X : T (G X) ⟶ G (T X)`,
that is compatible with the unit and multiplication of `T` and with the counit and
comultiplication of `G`.

Such a law lifts `G` to a comonad on the Eilenberg–Moore category of `T`, sending an algebra
`(A, a)` to `(G A, Λ_A ≫ G a)` and a morphism `f` to `G f`, and it lifts `T` to a monad on the
Eilenberg–Moore category of `G`, sending a coalgebra `(A, c)` to `(T A, T c ≫ Λ_A)` and a
morphism `f` to `T f`. The counit, comultiplication, unit and multiplication of the lifts have
the components of `ε`, `δ`, `η` and `μ` as underlying maps. If `μ` is invertible, so is the
multiplication of the lifted monad, and if `δ` is invertible, so is the comultiplication of the
lifted comonad.

A coalgebra of the lifted comonad and an algebra of the lifted monad both amount to an object `A`
with a `T`-algebra structure `a` and a `G`-coalgebra structure `c` such that
`T c ≫ Λ_A ≫ G a = a ≫ c`. The two categories are equivalent by functors that keep the carrier,
both structure maps and the underlying morphisms.

## References

* J. Power and H. Watanabe, *Combining a monad and a comonad*, Theoret. Comput. Sci. 280 (2002),
  137–162.
-/

@[expose] public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

/-- A mixed distributive law of a monad `T`, with unit `η` and multiplication `μ`, over a comonad
`G`, with counit `ε` and comultiplication `δ`, on `C`: a natural transformation
`Λ : G ⋙ T ⟶ T ⋙ G`, with components `Λ_X : T (G X) ⟶ G (T X)`, such that for every `X`

* `η_{G X} ≫ Λ_X = G η_X`,
* `μ_{G X} ≫ Λ_X = T Λ_X ≫ Λ_{T X} ≫ G μ_X`,
* `Λ_X ≫ ε_{T X} = T ε_X`,
* `Λ_X ≫ δ_{T X} = T δ_X ≫ Λ_{G X} ≫ G Λ_X`. -/
@[ext]
structure MixedDistributiveLaw (T : Monad C) (G : Comonad C) extends
    NatTrans (G.toFunctor ⋙ T.toFunctor) (T.toFunctor ⋙ G.toFunctor) where
  /-- Compatibility with the unit of `T`: `η_{G X} ≫ Λ_X = G η_X`. -/
  app_η (X : C) : T.η.app (G.obj X) ≫ app X = G.map (T.η.app X) := by cat_disch
  /-- Compatibility with the multiplication of `T`: `μ_{G X} ≫ Λ_X = T Λ_X ≫ Λ_{T X} ≫ G μ_X`. -/
  app_μ (X : C) :
    T.μ.app (G.obj X) ≫ app X = T.map (app X) ≫ app (T.obj X) ≫ G.map (T.μ.app X) := by
    cat_disch
  /-- Compatibility with the counit of `G`: `Λ_X ≫ ε_{T X} = T ε_X`. -/
  app_ε (X : C) : app X ≫ G.ε.app (T.obj X) = T.map (G.ε.app X) := by cat_disch
  /-- Compatibility with the comultiplication of `G`:
  `Λ_X ≫ δ_{T X} = T δ_X ≫ Λ_{G X} ≫ G Λ_X`. -/
  app_δ (X : C) :
    app X ≫ G.δ.app (T.obj X) = T.map (G.δ.app X) ≫ app (G.obj X) ≫ G.map (app X) := by
    cat_disch

namespace MixedDistributiveLaw

variable {T : Monad C} {G : Comonad C} (Λ : MixedDistributiveLaw T G)

initialize_simps_projections MixedDistributiveLaw (+toNatTrans, -app)

attribute [reassoc (attr := simp)] app_η app_ε
attribute [reassoc] app_μ app_δ

/-- Naturality of a mixed distributive law `Λ` with the composite functors unfolded:
`T (G f) ≫ Λ_Y = Λ_X ≫ G (T f)` for every `f : X ⟶ Y`. -/
@[reassoc]
theorem naturality_map {X Y : C} (f : X ⟶ Y) :
    T.map (G.map f) ≫ Λ.app Y = Λ.app X ≫ G.map (T.map f) :=
  Λ.naturality f

/-- For a mixed distributive law `Λ`, the `T`-algebra `(G A, Λ_A ≫ G a)` obtained from a
`T`-algebra `(A, a)`. -/
@[simps]
def liftAlgebraObj (A : T.Algebra) : T.Algebra where
  A := G.obj A.A
  a := Λ.app A.A ≫ G.map A.a
  unit := by
    rw [← Category.assoc, Λ.app_η]
    exact (G.map_comp _ _).symm.trans ((congrArg (fun f ↦ G.map f) A.unit).trans (G.map_id _))
  assoc := by
    calc
      T.μ.app (G.obj A.A) ≫ (Λ.app A.A ≫ G.map A.a) =
          (T.μ.app (G.obj A.A) ≫ Λ.app A.A) ≫ G.map A.a :=
        (Category.assoc _ _ _).symm
      _ = (T.map (Λ.app A.A) ≫ Λ.app (T.obj A.A) ≫ G.map (T.μ.app A.A)) ≫
          G.map A.a := congrArg (fun f ↦ f ≫ G.map A.a) (Λ.app_μ A.A)
      _ = T.map (Λ.app A.A) ≫
          (Λ.app (T.obj A.A) ≫ (G.map (T.μ.app A.A) ≫ G.map A.a)) := by
        simp only [Category.assoc]
      _ = T.map (Λ.app A.A) ≫
          (Λ.app (T.obj A.A) ≫ G.map (T.μ.app A.A ≫ A.a)) := by
        rw [G.map_comp]
      _ = T.map (Λ.app A.A) ≫
          (Λ.app (T.obj A.A) ≫ G.map (T.map A.a ≫ A.a)) := by
        exact congrArg
          (fun f ↦ T.map (Λ.app A.A) ≫ (Λ.app (T.obj A.A) ≫ G.map f)) A.assoc
      _ = T.map (Λ.app A.A) ≫
          (Λ.app (T.obj A.A) ≫ (G.map (T.map A.a) ≫ G.map A.a)) := by
        rw [G.map_comp]
      _ = T.map (Λ.app A.A) ≫
          ((T.map (G.map A.a) ≫ Λ.app A.A) ≫ G.map A.a) := by
        simpa only [Category.assoc] using
          congrArg (fun f ↦ T.map (Λ.app A.A) ≫ (f ≫ G.map A.a))
            (Λ.naturality_map A.a).symm
      _ = T.map (Λ.app A.A ≫ G.map A.a) ≫ (Λ.app A.A ≫ G.map A.a) := by
        simp only [Functor.map_comp, Category.assoc]

/-- For a mixed distributive law `Λ`, the morphism
`G f : (G A, Λ_A ≫ G a_A) ⟶ (G B, Λ_B ≫ G a_B)` of `T`-algebras obtained from a morphism
`f : A ⟶ B` of `T`-algebras. -/
@[simps]
def liftAlgebraMap {A B : T.Algebra} (f : A ⟶ B) :
    Λ.liftAlgebraObj A ⟶ Λ.liftAlgebraObj B where
  f := G.map f.f
  h := by
    calc
      T.map (G.map f.f) ≫ (Λ.app B.A ≫ G.map B.a) =
          (T.map (G.map f.f) ≫ Λ.app B.A) ≫ G.map B.a :=
        (Category.assoc _ _ _).symm
      _ = (Λ.app A.A ≫ G.map (T.map f.f)) ≫ G.map B.a :=
        congrArg (fun g ↦ g ≫ G.map B.a) (Λ.naturality_map f.f)
      _ = Λ.app A.A ≫ (G.map (T.map f.f) ≫ G.map B.a) :=
        Category.assoc _ _ _
      _ = Λ.app A.A ≫ G.map (T.map f.f ≫ B.a) := by rw [G.map_comp]
      _ = Λ.app A.A ≫ G.map (A.a ≫ f.f) := by rw [f.h]
      _ = Λ.app A.A ≫ (G.map A.a ≫ G.map f.f) := by rw [G.map_comp]
      _ = (Λ.app A.A ≫ G.map A.a) ≫ G.map f.f :=
        (Category.assoc _ _ _).symm

/-- The lift of `G` to `T`-algebras along a mixed distributive law `Λ`: the endofunctor of
`T.Algebra` sending `(A, a)` to `(G A, Λ_A ≫ G a)` and a morphism `f` to the morphism with
underlying map `G f`. -/
@[simps]
def liftFunctorToAlgebra : T.Algebra ⥤ T.Algebra where
  obj := Λ.liftAlgebraObj
  map := Λ.liftAlgebraMap
  map_id A := Monad.Algebra.Hom.ext (G.map_id A.A)
  map_comp f g := Monad.Algebra.Hom.ext (G.map_comp f.f g.f)

/-- The counit `Λ.liftFunctorToAlgebra ⟶ 𝟭 T.Algebra` of the lift of `G` to `T`-algebras:
its component at `A` is the algebra morphism with underlying map `ε_A : G A ⟶ A`. -/
def liftCounit : Λ.liftFunctorToAlgebra ⟶ 𝟭 T.Algebra where
  app A :=
    { f := G.ε.app A.A
      h := by
        calc
          T.map (G.ε.app A.A) ≫ A.a =
              (Λ.app A.A ≫ G.ε.app (T.obj A.A)) ≫ A.a :=
            congrArg (fun f ↦ f ≫ A.a) (Λ.app_ε A.A).symm
          _ = Λ.app A.A ≫ (G.ε.app (T.obj A.A) ≫ A.a) := Category.assoc _ _ _
          _ = Λ.app A.A ≫ (G.map A.a ≫ G.ε.app A.A) :=
            congrArg (fun f ↦ Λ.app A.A ≫ f) (G.ε.naturality A.a).symm
          _ = (Λ.app A.A ≫ G.map A.a) ≫ G.ε.app A.A :=
            (Category.assoc _ _ _).symm }
  naturality _ _ f := by
    apply Monad.Algebra.Hom.ext
    exact G.ε.naturality f.f

/-- The component of `Λ.liftCounit` at `A` has underlying map `ε_A`. -/
@[simp]
theorem liftCounit_app_f (A : T.Algebra) :
    (Λ.liftCounit.app A).f = G.ε.app A.A :=
  rfl

/-- The comultiplication `Λ.liftFunctorToAlgebra ⟶ Λ.liftFunctorToAlgebra ⋙
Λ.liftFunctorToAlgebra` of the lift of `G` to `T`-algebras: its component at `A` is the algebra
morphism with underlying map `δ_A : G A ⟶ G (G A)`. -/
def liftComultiplication :
    Λ.liftFunctorToAlgebra ⟶ Λ.liftFunctorToAlgebra ⋙ Λ.liftFunctorToAlgebra where
  app A :=
    { f := G.δ.app A.A
      h := by
        calc
          T.map (G.δ.app A.A) ≫
              (Λ.app (G.obj A.A) ≫ G.map (Λ.app A.A ≫ G.map A.a)) =
              (T.map (G.δ.app A.A) ≫ Λ.app (G.obj A.A) ≫ G.map (Λ.app A.A)) ≫
                G.map (G.map A.a) := by
            simp only [Functor.map_comp, Category.assoc]
          _ = (Λ.app A.A ≫ G.δ.app (T.obj A.A)) ≫ G.map (G.map A.a) :=
            congrArg (fun f ↦ f ≫ G.map (G.map A.a)) (Λ.app_δ A.A).symm
          _ = Λ.app A.A ≫ (G.δ.app (T.obj A.A) ≫ G.map (G.map A.a)) :=
            Category.assoc _ _ _
          _ = Λ.app A.A ≫ (G.map A.a ≫ G.δ.app A.A) :=
            congrArg (fun f ↦ Λ.app A.A ≫ f) (G.δ.naturality A.a).symm
          _ = (Λ.app A.A ≫ G.map A.a) ≫ G.δ.app A.A :=
            (Category.assoc _ _ _).symm }
  naturality _ _ f := by
    apply Monad.Algebra.Hom.ext
    exact G.δ.naturality f.f

/-- The component of `Λ.liftComultiplication` at `A` has underlying map `δ_A`. -/
@[simp]
theorem liftComultiplication_app_f (A : T.Algebra) :
    (Λ.liftComultiplication.app A).f = G.δ.app A.A :=
  rfl

/-- The comonad on `T.Algebra` lifting `G` along `Λ`. Its endofunctor is
`Λ.liftFunctorToAlgebra`, sending `(A, a)` to `(G A, Λ_A ≫ G a)` and `f` to `G f`; its counit
`Λ.liftCounit` and comultiplication `Λ.liftComultiplication` have underlying components `ε_A`
and `δ_A`. -/
def liftComonadToAlgebra : Comonad T.Algebra where
  toFunctor := Λ.liftFunctorToAlgebra
  ε := Λ.liftCounit
  δ := Λ.liftComultiplication
  coassoc A := by
    apply Monad.Algebra.Hom.ext
    exact G.coassoc A.A
  left_counit A := by
    apply Monad.Algebra.Hom.ext
    exact G.left_counit A.A
  right_counit A := by
    apply Monad.Algebra.Hom.ext
    exact G.right_counit A.A

/-- The carrier of `Λ.liftComonadToAlgebra.obj A` is `G A`. -/
@[simp]
theorem liftComonadToAlgebra_obj_A (A : T.Algebra) :
    (Λ.liftComonadToAlgebra.obj A).A = G.obj A.A :=
  rfl

/-- The action of `Λ.liftComonadToAlgebra.obj A` is `Λ_A ≫ G a`. -/
@[simp]
theorem liftComonadToAlgebra_obj_a (A : T.Algebra) :
    (Λ.liftComonadToAlgebra.obj A).a = Λ.app A.A ≫ G.map A.a :=
  rfl

/-- The underlying map of `Λ.liftComonadToAlgebra.map f` is `G f`. -/
@[simp]
theorem liftComonadToAlgebra_map_f {A B : T.Algebra} (f : A ⟶ B) :
    (Λ.liftComonadToAlgebra.map f).f = G.map f.f :=
  rfl

/-- The counit of `Λ.liftComonadToAlgebra` has underlying components `ε_A`. -/
@[simp]
theorem liftComonadToAlgebra_ε_app_f (A : T.Algebra) :
    (Λ.liftComonadToAlgebra.ε.app A).f = G.ε.app A.A :=
  rfl

/-- The comultiplication of `Λ.liftComonadToAlgebra` has underlying components `δ_A`. -/
@[simp]
theorem liftComonadToAlgebra_δ_app_f (A : T.Algebra) :
    (Λ.liftComonadToAlgebra.δ.app A).f = G.δ.app A.A :=
  rfl

/-- For a mixed distributive law `Λ`, the `G`-coalgebra `(T A, T c ≫ Λ_A)` obtained from a
`G`-coalgebra `(A, c)`. -/
@[simps]
def liftCoalgebraObj (A : G.Coalgebra) : G.Coalgebra where
  A := T.obj A.A
  a := T.map A.a ≫ Λ.app A.A
  counit := by
    rw [Category.assoc, Λ.app_ε]
    exact (T.toFunctor.map_comp _ _).symm.trans
      ((congrArg (fun f ↦ T.map f) A.counit).trans (T.toFunctor.map_id A.A))
  coassoc := by
    calc
      (T.map A.a ≫ Λ.app A.A) ≫ G.δ.app (T.obj A.A) =
          T.map A.a ≫ (Λ.app A.A ≫ G.δ.app (T.obj A.A)) := Category.assoc _ _ _
      _ = T.map A.a ≫
          (T.map (G.δ.app A.A) ≫ Λ.app (G.obj A.A) ≫ G.map (Λ.app A.A)) :=
        congrArg (fun f ↦ T.map A.a ≫ f) (Λ.app_δ A.A)
      _ = T.map (A.a ≫ G.δ.app A.A) ≫
          (Λ.app (G.obj A.A) ≫ G.map (Λ.app A.A)) := by
        simp only [Functor.map_comp, Category.assoc]
      _ = T.map (A.a ≫ G.map A.a) ≫
          (Λ.app (G.obj A.A) ≫ G.map (Λ.app A.A)) := by
        exact congrArg
          (fun f ↦ T.map f ≫ (Λ.app (G.obj A.A) ≫ G.map (Λ.app A.A))) A.coassoc
      _ = T.map A.a ≫
          (T.map (G.map A.a) ≫ Λ.app (G.obj A.A) ≫ G.map (Λ.app A.A)) := by
        simp only [Functor.map_comp, Category.assoc]
      _ = T.map A.a ≫
          (Λ.app A.A ≫ G.map (T.map A.a) ≫ G.map (Λ.app A.A)) := by
        simpa only [Category.assoc] using
          congrArg (fun f ↦ T.map A.a ≫ (f ≫ G.map (Λ.app A.A)))
            (Λ.naturality_map A.a)
      _ = (T.map A.a ≫ Λ.app A.A) ≫ G.map (T.map A.a ≫ Λ.app A.A) := by
        simp only [Functor.map_comp, Category.assoc]

/-- For a mixed distributive law `Λ`, the morphism
`T f : (T A, T c_A ≫ Λ_A) ⟶ (T B, T c_B ≫ Λ_B)` of `G`-coalgebras obtained from a morphism
`f : A ⟶ B` of `G`-coalgebras. -/
@[simps]
def liftCoalgebraMap {A B : G.Coalgebra} (f : A ⟶ B) :
    Λ.liftCoalgebraObj A ⟶ Λ.liftCoalgebraObj B where
  f := T.map f.f
  h := by
    calc
      (T.map A.a ≫ Λ.app A.A) ≫ G.map (T.map f.f) =
          T.map A.a ≫ (Λ.app A.A ≫ G.map (T.map f.f)) := Category.assoc _ _ _
      _ = T.map A.a ≫ (T.map (G.map f.f) ≫ Λ.app B.A) :=
        congrArg (fun g ↦ T.map A.a ≫ g) (Λ.naturality_map f.f).symm
      _ = T.map (A.a ≫ G.map f.f) ≫ Λ.app B.A := by
        simp only [Functor.map_comp, Category.assoc]
      _ = T.map (f.f ≫ B.a) ≫ Λ.app B.A := by rw [f.h]
      _ = T.map f.f ≫ (T.map B.a ≫ Λ.app B.A) := by
        simp only [Functor.map_comp, Category.assoc]

/-- The lift of `T` to `G`-coalgebras along a mixed distributive law `Λ`: the endofunctor of
`G.Coalgebra` sending `(A, c)` to `(T A, T c ≫ Λ_A)` and a morphism `f` to the morphism with
underlying map `T f`. -/
@[simps]
def liftFunctorToCoalgebra : G.Coalgebra ⥤ G.Coalgebra where
  obj := Λ.liftCoalgebraObj
  map := Λ.liftCoalgebraMap
  map_id A := Comonad.Coalgebra.Hom.ext (T.map_id A.A)
  map_comp f g := Comonad.Coalgebra.Hom.ext (T.map_comp f.f g.f)

/-- The unit `𝟭 G.Coalgebra ⟶ Λ.liftFunctorToCoalgebra` of the lift of `T` to `G`-coalgebras:
its component at `A` is the coalgebra morphism with underlying map `η_A : A ⟶ T A`. -/
def liftUnit : 𝟭 G.Coalgebra ⟶ Λ.liftFunctorToCoalgebra where
  app A :=
    { f := T.η.app A.A
      h := by
        calc
          A.a ≫ G.map (T.η.app A.A) = A.a ≫
              (T.η.app (G.obj A.A) ≫ Λ.app A.A) :=
            congrArg (fun f ↦ A.a ≫ f) (Λ.app_η A.A).symm
          _ = (A.a ≫ T.η.app (G.obj A.A)) ≫ Λ.app A.A :=
            (Category.assoc _ _ _).symm
          _ = (T.η.app A.A ≫ T.map A.a) ≫ Λ.app A.A := by
            simpa only [Functor.id_obj, Functor.id_map] using
              congrArg (fun f ↦ f ≫ Λ.app A.A) (T.η.naturality A.a)
          _ = T.η.app A.A ≫ (T.map A.a ≫ Λ.app A.A) := Category.assoc _ _ _ }
  naturality _ _ f := by
    apply Comonad.Coalgebra.Hom.ext
    exact T.η.naturality f.f

/-- The component of `Λ.liftUnit` at `A` has underlying map `η_A`. -/
@[simp]
theorem liftUnit_app_f (A : G.Coalgebra) :
    (Λ.liftUnit.app A).f = T.η.app A.A :=
  rfl

/-- The multiplication `Λ.liftFunctorToCoalgebra ⋙ Λ.liftFunctorToCoalgebra ⟶
Λ.liftFunctorToCoalgebra` of the lift of `T` to `G`-coalgebras: its component at `A` is the
coalgebra morphism with underlying map `μ_A : T (T A) ⟶ T A`. -/
def liftMultiplication :
    Λ.liftFunctorToCoalgebra ⋙ Λ.liftFunctorToCoalgebra ⟶ Λ.liftFunctorToCoalgebra where
  app A :=
    { f := T.μ.app A.A
      h := by
        calc
          (T.map (T.map A.a ≫ Λ.app A.A) ≫ Λ.app (T.obj A.A)) ≫
              G.map (T.μ.app A.A) =
              T.map (T.map A.a) ≫
                (T.map (Λ.app A.A) ≫ Λ.app (T.obj A.A) ≫ G.map (T.μ.app A.A)) := by
            simp only [Functor.map_comp, Category.assoc]
          _ = T.map (T.map A.a) ≫ (T.μ.app (G.obj A.A) ≫ Λ.app A.A) := by
            simpa only [Category.assoc] using
              congrArg (fun f ↦ T.map (T.map A.a) ≫ f) (Λ.app_μ A.A).symm
          _ = (T.map (T.map A.a) ≫ T.μ.app (G.obj A.A)) ≫ Λ.app A.A :=
            (Category.assoc _ _ _).symm
          _ = (T.μ.app A.A ≫ T.map A.a) ≫ Λ.app A.A :=
            congrArg (fun f ↦ f ≫ Λ.app A.A) (T.μ.naturality A.a)
          _ = T.μ.app A.A ≫ (T.map A.a ≫ Λ.app A.A) := Category.assoc _ _ _ }
  naturality _ _ f := by
    apply Comonad.Coalgebra.Hom.ext
    exact T.μ.naturality f.f

/-- The component of `Λ.liftMultiplication` at `A` has underlying map `μ_A`. -/
@[simp]
theorem liftMultiplication_app_f (A : G.Coalgebra) :
    (Λ.liftMultiplication.app A).f = T.μ.app A.A :=
  rfl

/-- The monad on `G.Coalgebra` lifting `T` along `Λ`. Its endofunctor is
`Λ.liftFunctorToCoalgebra`, sending `(A, c)` to `(T A, T c ≫ Λ_A)` and `f` to `T f`; its unit
`Λ.liftUnit` and multiplication `Λ.liftMultiplication` have underlying components `η_A` and
`μ_A`. -/
def liftMonadToCoalgebra : Monad G.Coalgebra where
  toFunctor := Λ.liftFunctorToCoalgebra
  η := Λ.liftUnit
  μ := Λ.liftMultiplication
  assoc A := by
    apply Comonad.Coalgebra.Hom.ext
    exact T.assoc A.A
  left_unit A := by
    apply Comonad.Coalgebra.Hom.ext
    exact T.left_unit A.A
  right_unit A := by
    apply Comonad.Coalgebra.Hom.ext
    exact T.right_unit A.A

/-- The carrier of `Λ.liftMonadToCoalgebra.obj A` is `T A`. -/
@[simp]
theorem liftMonadToCoalgebra_obj_A (A : G.Coalgebra) :
    (Λ.liftMonadToCoalgebra.obj A).A = T.obj A.A :=
  rfl

/-- The coaction of `Λ.liftMonadToCoalgebra.obj A` is `T c ≫ Λ_A`. -/
@[simp]
theorem liftMonadToCoalgebra_obj_a (A : G.Coalgebra) :
    (Λ.liftMonadToCoalgebra.obj A).a = T.map A.a ≫ Λ.app A.A :=
  rfl

/-- The underlying map of `Λ.liftMonadToCoalgebra.map f` is `T f`. -/
@[simp]
theorem liftMonadToCoalgebra_map_f {A B : G.Coalgebra} (f : A ⟶ B) :
    (Λ.liftMonadToCoalgebra.map f).f = T.map f.f :=
  rfl

/-- The unit of `Λ.liftMonadToCoalgebra` has underlying components `η_A`. -/
@[simp]
theorem liftMonadToCoalgebra_η_app_f (A : G.Coalgebra) :
    (Λ.liftMonadToCoalgebra.η.app A).f = T.η.app A.A :=
  rfl

/-- The multiplication of `Λ.liftMonadToCoalgebra` has underlying components `μ_A`. -/
@[simp]
theorem liftMonadToCoalgebra_μ_app_f (A : G.Coalgebra) :
    (Λ.liftMonadToCoalgebra.μ.app A).f = T.μ.app A.A :=
  rfl

/-- If the multiplication `μ` of `T` is invertible, so is the multiplication of the lifted monad
`Λ.liftMonadToCoalgebra`. -/
instance liftMonadToCoalgebra_multiplication_isIso [IsIso T.μ] :
    IsIso Λ.liftMonadToCoalgebra.μ := by
  have (A : G.Coalgebra) : IsIso (Λ.liftMonadToCoalgebra.μ.app A) := by
    have : IsIso (G.forget.map (Λ.liftMonadToCoalgebra.μ.app A)) := by
      change IsIso (T.μ.app A.A)
      infer_instance
    exact isIso_of_reflects_iso _ G.forget
  exact NatIso.isIso_of_isIso_app _

/-- If the comultiplication `δ` of `G` is invertible, so is the comultiplication of the lifted
comonad `Λ.liftComonadToAlgebra`. -/
instance liftComonadToAlgebra_comultiplication_isIso [IsIso G.δ] :
    IsIso Λ.liftComonadToAlgebra.δ := by
  have (A : T.Algebra) : IsIso (Λ.liftComonadToAlgebra.δ.app A) := by
    have : IsIso (T.forget.map (Λ.liftComonadToAlgebra.δ.app A)) := by
      change IsIso (G.δ.app A.A)
      infer_instance
    exact isIso_of_reflects_iso _ T.forget
  exact NatIso.isIso_of_isIso_app _

/-- The functor from coalgebras of the lifted comonad `Λ.liftComonadToAlgebra` to algebras of the
lifted monad `Λ.liftMonadToCoalgebra`. A coalgebra of the lifted comonad is a `T`-algebra `(A, a)`
with a `G`-coalgebra structure `c : A ⟶ G A` that is an algebra morphism
`(A, a) ⟶ (G A, Λ_A ≫ G a)`. It goes to the `G`-coalgebra `(A, c)` with the action `a`, which is a
coalgebra morphism `(T A, T c ≫ Λ_A) ⟶ (A, c)`. A morphism goes to the morphism with the same
underlying map. -/
def coalgebraToAlgebra :
    Λ.liftComonadToAlgebra.Coalgebra ⥤ Λ.liftMonadToCoalgebra.Algebra where
  obj A :=
    { A :=
        { A := A.A.A
          a := A.a.f
          counit := congrArg (fun f : A.A ⟶ A.A ↦ f.f) A.counit
          coassoc := congrArg
            (fun f : A.A ⟶ (Λ.liftComonadToAlgebra).obj
              ((Λ.liftComonadToAlgebra).obj A.A) ↦ f.f) A.coassoc }
      a :=
        { f := A.A.a
          h := by
            simpa only [liftMonadToCoalgebra, liftFunctorToCoalgebra, liftCoalgebraObj,
              liftComonadToAlgebra, liftFunctorToAlgebra, liftAlgebraObj,
              Category.assoc] using A.a.h }
      unit := by
        apply Comonad.Coalgebra.Hom.ext
        exact A.A.unit
      assoc := by
        apply Comonad.Coalgebra.Hom.ext
        exact A.A.assoc }
  map {A B} f :=
    { f :=
        { f := f.f.f
          h := by
            have h := congrArg
              (fun g : A.A ⟶ Λ.liftAlgebraObj B.A ↦ g.f) f.h
            change A.a.f ≫ G.map f.f.f = f.f.f ≫ B.a.f at h
            exact h }
      h := by
        apply Comonad.Coalgebra.Hom.ext
        exact f.f.h }
  map_id A := by
    apply Monad.Algebra.Hom.ext
    apply Comonad.Coalgebra.Hom.ext
    rfl
  map_comp f g := by
    apply Monad.Algebra.Hom.ext
    apply Comonad.Coalgebra.Hom.ext
    rfl

/-- The functor from algebras of the lifted monad `Λ.liftMonadToCoalgebra` to coalgebras of the
lifted comonad `Λ.liftComonadToAlgebra`. An algebra of the lifted monad is a `G`-coalgebra
`(A, c)` with a `T`-algebra structure `a : T A ⟶ A` that is a coalgebra morphism
`(T A, T c ≫ Λ_A) ⟶ (A, c)`. It goes to the `T`-algebra `(A, a)` with the coaction `c`, which is
an algebra morphism `(A, a) ⟶ (G A, Λ_A ≫ G a)`. A morphism goes to the morphism with the same
underlying map. -/
def algebraToCoalgebra :
    Λ.liftMonadToCoalgebra.Algebra ⥤ Λ.liftComonadToAlgebra.Coalgebra where
  obj A :=
    { A :=
        { A := A.A.A
          a := A.a.f
          unit := congrArg (fun f : A.A ⟶ A.A ↦ f.f) A.unit
          assoc := congrArg
            (fun f : (Λ.liftMonadToCoalgebra).obj
              ((Λ.liftMonadToCoalgebra).obj A.A) ⟶ A.A ↦ f.f) A.assoc }
      a :=
        { f := A.A.a
          h := by
            change T.map A.A.a ≫ (Λ.app A.A.A ≫ G.map A.a.f) = A.a.f ≫ A.A.a
            have h := A.a.h
            change (T.map A.A.a ≫ Λ.app A.A.A) ≫ G.map A.a.f =
              A.a.f ≫ A.A.a at h
            simpa only [Category.assoc] using h }
      counit := by
        apply Monad.Algebra.Hom.ext
        exact A.A.counit
      coassoc := by
        apply Monad.Algebra.Hom.ext
        exact A.A.coassoc }
  map {A B} f :=
    { f :=
        { f := f.f.f
          h := by
            have h := congrArg
              (fun g : Λ.liftCoalgebraObj A.A ⟶ B.A ↦ g.f) f.h
            change T.map f.f.f ≫ B.a.f = A.a.f ≫ f.f.f at h
            exact h }
      h := by
        apply Monad.Algebra.Hom.ext
        exact f.f.h }
  map_id A := by
    apply Comonad.Coalgebra.Hom.ext
    apply Monad.Algebra.Hom.ext
    rfl
  map_comp f g := by
    apply Comonad.Coalgebra.Hom.ext
    apply Monad.Algebra.Hom.ext
    rfl

/-- Coalgebras of the lifted comonad `Λ.liftComonadToAlgebra` are equivalent to algebras of the
lifted monad `Λ.liftMonadToCoalgebra`. The functor is `Λ.coalgebraToAlgebra`, the inverse is
`Λ.algebraToCoalgebra`, and the components of the unit and counit isomorphisms and of their
inverses all have identity underlying maps. -/
def coalgebraEquivAlgebra :
    Λ.liftComonadToAlgebra.Coalgebra ≌ Λ.liftMonadToCoalgebra.Algebra where
  functor := Λ.coalgebraToAlgebra
  inverse := Λ.algebraToCoalgebra
  unitIso :=
    NatIso.ofComponents (fun A ↦ Iso.refl A) (by
      intro X Y f
      apply Comonad.Coalgebra.Hom.ext
      apply Monad.Algebra.Hom.ext
      change f.f.f ≫ 𝟙 Y.A.A = 𝟙 X.A.A ≫ f.f.f
      simp)
  counitIso :=
    NatIso.ofComponents (fun A ↦ Iso.refl A) (by
      intro X Y f
      apply Monad.Algebra.Hom.ext
      apply Comonad.Coalgebra.Hom.ext
      change f.f.f ≫ 𝟙 Y.A.A = 𝟙 X.A.A ≫ f.f.f
      simp)
  functor_unitIso_comp A := by
    apply Monad.Algebra.Hom.ext
    apply Comonad.Coalgebra.Hom.ext
    change (𝟙 A.A.A) ≫ 𝟙 A.A.A = 𝟙 A.A.A
    simp

end MixedDistributiveLaw

end CategoryTheory
