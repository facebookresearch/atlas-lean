/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monad.MixedDistributiveLawKleisli
import MathlibExt.CategoryTheory.Monad.MixedDistributiveLawCokleisli
import Mathlib.CategoryTheory.Types.Basic

/-!
# Tests for mixed distributive laws

The generic tests use an arbitrary category, with independent object and morphism universes. The
concrete tests use the writer monad `ℕ × -` and the environment comonad `Bool × -` on types, with
the law `(n, (e, x)) ↦ (e, (n, x))`; neither is idempotent. Discarding the writer effect is a
natural transformation that satisfies every law but the counit law, so it is no mixed distributive
law. A colored natural number carries an addition action and a color-reading coaction that are
compatible, whereas a parity coaction is not compatible with addition. Compatible Kleisli arrows
carry a nonzero writer effect, and compatible co-Kleisli arrows read the same environment twice.
-/

open CategoryTheory

namespace MixedDistributiveLawTests

section Generic

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C} {G : Comonad C}
  (Λ : MixedDistributiveLaw T G)

-- Naturality of the law with the composite functors unfolded.
example {X Y : C} (f : X ⟶ Y) :
    T.map (G.map f) ≫ Λ.app Y = Λ.app X ≫ G.map (T.map f) :=
  Λ.naturality_map f

-- Two laws with the same components are equal, and the unit and counit laws are `simp` lemmas.
example (Λ' : MixedDistributiveLaw T G) (h : Λ.app = Λ'.app) : Λ = Λ' :=
  MixedDistributiveLaw.ext h

example (X : C) {Y : C} (g : G.obj (T.obj X) ⟶ Y) :
    T.η.app (G.obj X) ≫ Λ.app X ≫ g = G.map (T.η.app X) ≫ g := by
  simp

example (X : C) : Λ.app X ≫ G.ε.app (T.obj X) = T.map (G.ε.app X) := by
  simp

example {X Y : C} (f : X ⟶ Y) :
    (G.toFunctor ⋙ T.toFunctor).map f ≫ Λ.toNatTrans.app Y =
      Λ.toNatTrans.app X ≫ (T.toFunctor ⋙ G.toFunctor).map f :=
  Λ.toNatTrans.naturality f

-- The lifted comonad on `T`-algebras is built from the displayed object, morphism, counit and
-- comultiplication data, with the transported action `Λ_A ≫ G a`.
example (A : T.Algebra) : Λ.liftComonadToAlgebra.obj A = Λ.liftAlgebraObj A := rfl

example (A : T.Algebra) : (Λ.liftAlgebraObj A).A = G.obj A.A := rfl

example (A : T.Algebra) : (Λ.liftAlgebraObj A).a = Λ.app A.A ≫ G.map A.a := rfl

example {A B : T.Algebra} (f : A ⟶ B) :
    Λ.liftFunctorToAlgebra.map f = Λ.liftAlgebraMap f := rfl

example {A B : T.Algebra} (f : A ⟶ B) : (Λ.liftAlgebraMap f).f = G.map f.f := rfl

example : Λ.liftComonadToAlgebra.ε = Λ.liftCounit := rfl

example : Λ.liftComonadToAlgebra.δ = Λ.liftComultiplication := rfl

example (A : T.Algebra) : (Λ.liftComonadToAlgebra.ε.app A).f = G.ε.app A.A :=
  Λ.liftCounit_app_f A

example (A : T.Algebra) : (Λ.liftComonadToAlgebra.δ.app A).f = G.δ.app A.A :=
  Λ.liftComultiplication_app_f A

-- `simp` sees through the lifted comonad.
example (A : T.Algebra) : (Λ.liftComonadToAlgebra.obj A).A = G.obj A.A :=
  Λ.liftComonadToAlgebra_obj_A A

example (A : T.Algebra) : (Λ.liftComonadToAlgebra.obj A).a = Λ.app A.A ≫ G.map A.a :=
  Λ.liftComonadToAlgebra_obj_a A

example {A B : T.Algebra} (f : A ⟶ B) : (Λ.liftComonadToAlgebra.map f).f = G.map f.f :=
  Λ.liftComonadToAlgebra_map_f f

example (A : T.Algebra) : (Λ.liftComonadToAlgebra.ε.app A).f = G.ε.app A.A :=
  Λ.liftComonadToAlgebra_ε_app_f A

example (A : T.Algebra) : (Λ.liftComonadToAlgebra.δ.app A).f = G.δ.app A.A :=
  Λ.liftComonadToAlgebra_δ_app_f A

example (A : T.Algebra) :
    T.map (Λ.liftComonadToAlgebra.ε.app A).f ≫ A.a =
      (Λ.liftComonadToAlgebra.obj A).a ≫ (Λ.liftComonadToAlgebra.ε.app A).f := by
  simp

example (A : T.Algebra) :
    (Λ.liftComonadToAlgebra.δ.app A).f ≫ (Λ.liftComonadToAlgebra.map
      (Λ.liftComonadToAlgebra.ε.app A)).f = 𝟙 (Λ.liftComonadToAlgebra.obj A).A := by
  simp

-- The lifted monad on `G`-coalgebras, with the transported coaction `T c ≫ Λ_A`.
example (A : G.Coalgebra) : Λ.liftMonadToCoalgebra.obj A = Λ.liftCoalgebraObj A := rfl

example (A : G.Coalgebra) : (Λ.liftCoalgebraObj A).A = T.obj A.A := rfl

example (A : G.Coalgebra) : (Λ.liftCoalgebraObj A).a = T.map A.a ≫ Λ.app A.A := rfl

example {A B : G.Coalgebra} (f : A ⟶ B) :
    Λ.liftFunctorToCoalgebra.map f = Λ.liftCoalgebraMap f := rfl

example {A B : G.Coalgebra} (f : A ⟶ B) : (Λ.liftCoalgebraMap f).f = T.map f.f := rfl

example : Λ.liftMonadToCoalgebra.η = Λ.liftUnit := rfl

example : Λ.liftMonadToCoalgebra.μ = Λ.liftMultiplication := rfl

example (A : G.Coalgebra) : (Λ.liftMonadToCoalgebra.η.app A).f = T.η.app A.A :=
  Λ.liftUnit_app_f A

example (A : G.Coalgebra) : (Λ.liftMonadToCoalgebra.μ.app A).f = T.μ.app A.A :=
  Λ.liftMultiplication_app_f A

-- `simp` sees through the lifted monad.
example (A : G.Coalgebra) : (Λ.liftMonadToCoalgebra.obj A).A = T.obj A.A :=
  Λ.liftMonadToCoalgebra_obj_A A

example (A : G.Coalgebra) : (Λ.liftMonadToCoalgebra.obj A).a = T.map A.a ≫ Λ.app A.A :=
  Λ.liftMonadToCoalgebra_obj_a A

example {A B : G.Coalgebra} (f : A ⟶ B) : (Λ.liftMonadToCoalgebra.map f).f = T.map f.f :=
  Λ.liftMonadToCoalgebra_map_f f

example (A : G.Coalgebra) : (Λ.liftMonadToCoalgebra.η.app A).f = T.η.app A.A :=
  Λ.liftMonadToCoalgebra_η_app_f A

example (A : G.Coalgebra) : (Λ.liftMonadToCoalgebra.μ.app A).f = T.μ.app A.A :=
  Λ.liftMonadToCoalgebra_μ_app_f A

example (A : G.Coalgebra) :
    (Λ.liftMonadToCoalgebra.map (Λ.liftMonadToCoalgebra.η.app A)).f ≫
      (Λ.liftMonadToCoalgebra.μ.app A).f = 𝟙 (Λ.liftMonadToCoalgebra.obj A).A := by
  simp

-- Invertible multiplication and comultiplication lift.
example [IsIso T.μ] : IsIso Λ.liftMonadToCoalgebra.μ :=
  Λ.liftMonadToCoalgebra_multiplication_isIso

example [IsIso G.δ] : IsIso Λ.liftComonadToAlgebra.δ :=
  Λ.liftComonadToAlgebra_comultiplication_isIso

example [IsIso T.μ] (A : G.Coalgebra) : IsIso (Λ.liftMonadToCoalgebra.μ.app A) := inferInstance

example [IsIso G.δ] (A : T.Algebra) : IsIso (Λ.liftComonadToAlgebra.δ.app A) := inferInstance

-- A `T`-algebra structure `a` and a `G`-coalgebra structure `c` on one object, with
-- `T c ≫ Λ_X ≫ G a = a ≫ c`, form a coalgebra of the lifted comonad.
private def ofStructures (X : C) (a : T.obj X ⟶ X) (c : X ⟶ G.obj X)
    (haη : T.η.app X ≫ a = 𝟙 X) (haμ : T.μ.app X ≫ a = T.map a ≫ a)
    (hcε : c ≫ G.ε.app X = 𝟙 X) (hcδ : c ≫ G.δ.app X = c ≫ G.map c)
    (h : T.map c ≫ Λ.app X ≫ G.map a = a ≫ c) : Λ.liftComonadToAlgebra.Coalgebra where
  A := { A := X, a := a, unit := haη, assoc := haμ }
  a := { f := c, h := h }
  counit := by
    apply Monad.Algebra.Hom.ext
    exact hcε
  coassoc := by
    apply Monad.Algebra.Hom.ext
    exact hcδ

-- The equivalence keeps the carrier, exchanges the nesting of the two structure maps and keeps
-- the underlying morphisms.
example : Λ.coalgebraEquivAlgebra.functor = Λ.coalgebraToAlgebra := rfl

example : Λ.coalgebraEquivAlgebra.inverse = Λ.algebraToCoalgebra := rfl

example (A : Λ.liftComonadToAlgebra.Coalgebra) :
    (Λ.coalgebraToAlgebra.obj A).A.A = A.A.A := rfl

example (A : Λ.liftComonadToAlgebra.Coalgebra) :
    (Λ.coalgebraToAlgebra.obj A).A.a = A.a.f := rfl

example (A : Λ.liftComonadToAlgebra.Coalgebra) :
    (Λ.coalgebraToAlgebra.obj A).a.f = A.A.a := rfl

example {A B : Λ.liftComonadToAlgebra.Coalgebra} (f : A ⟶ B) :
    (Λ.coalgebraToAlgebra.map f).f.f = f.f.f := rfl

example (A : Λ.liftMonadToCoalgebra.Algebra) :
    (Λ.algebraToCoalgebra.obj A).A.a = A.a.f := rfl

example (A : Λ.liftMonadToCoalgebra.Algebra) :
    (Λ.algebraToCoalgebra.obj A).a.f = A.A.a := rfl

example {A B : Λ.liftMonadToCoalgebra.Algebra} (f : A ⟶ B) :
    (Λ.algebraToCoalgebra.map f).f.f = f.f.f := rfl

example (X : C) (a : T.obj X ⟶ X) (c : X ⟶ G.obj X)
    (haη : T.η.app X ≫ a = 𝟙 X) (haμ : T.μ.app X ≫ a = T.map a ≫ a)
    (hcε : c ≫ G.ε.app X = 𝟙 X) (hcδ : c ≫ G.δ.app X = c ≫ G.map c)
    (h : T.map c ≫ Λ.app X ≫ G.map a = a ≫ c) :
    (Λ.coalgebraToAlgebra.obj (ofStructures Λ X a c haη haμ hcε hcδ h)).A.a = c ∧
      (Λ.coalgebraToAlgebra.obj (ofStructures Λ X a c haη haμ hcε hcδ h)).a.f = a :=
  ⟨rfl, rfl⟩

example (A : Λ.liftComonadToAlgebra.Coalgebra) :
    ((Λ.coalgebraEquivAlgebra.unitIso.hom.app A).f).f = 𝟙 A.A.A := rfl

example (A : Λ.liftComonadToAlgebra.Coalgebra) :
    ((Λ.coalgebraEquivAlgebra.unitIso.inv.app A).f).f = 𝟙 A.A.A := rfl

example (A : Λ.liftMonadToCoalgebra.Algebra) :
    ((Λ.coalgebraEquivAlgebra.counitIso.hom.app A).f).f = 𝟙 A.A.A := rfl

example (A : Λ.liftMonadToCoalgebra.Algebra) :
    ((Λ.coalgebraEquivAlgebra.counitIso.inv.app A).f).f = 𝟙 A.A.A := rfl

-- Kleisli arrows of the lifted monad are the compatible arrows `A ⟶ T B`.
example (A B : Kleisli Λ.liftMonadToCoalgebra) (f : A ⟶ B) :
    (Λ.kleisliHomEquiv A B f).1 = f.of.f := rfl

example (A B : Kleisli Λ.liftMonadToCoalgebra)
    (p : {p : A.of.A ⟶ T.obj B.of.A // Λ.IsCoalgebraCompatible A.of B.of p}) :
    ((Λ.kleisliHomEquiv A B).symm p).of.f = p.1 := rfl

example (A : Kleisli Λ.liftMonadToCoalgebra) :
    Λ.kleisliHomEquiv A A (𝟙 A) = ⟨T.η.app A.of.A, Λ.isCoalgebraCompatible_unit A.of⟩ := rfl

example {A B D : Kleisli Λ.liftMonadToCoalgebra} (f : A ⟶ B) (g : B ⟶ D) :
    (Λ.kleisliHomEquiv A D (f ≫ g)).1 =
      (Λ.kleisliHomEquiv A B f).1 ≫ T.map (Λ.kleisliHomEquiv B D g).1 ≫ T.μ.app D.of.A := rfl

example {A B D : G.Coalgebra} {p : A.A ⟶ T.obj B.A} {q : B.A ⟶ T.obj D.A}
    (hp : Λ.IsCoalgebraCompatible A B p) (hq : Λ.IsCoalgebraCompatible B D q) :
    Λ.IsCoalgebraCompatible A D (p ≫ T.map q ≫ T.μ.app D.A) :=
  hp.kleisli_comp hq

example (A : Kleisli Λ.liftMonadToCoalgebra) :
    (Λ.underlyingKleisliFunctor.obj A).of = A.of.A :=
  Λ.underlyingKleisliFunctor_obj_of A

example {A B : Kleisli Λ.liftMonadToCoalgebra} (f : A ⟶ B) :
    (Λ.underlyingKleisliFunctor.map f).of = f.of.f :=
  Λ.underlyingKleisliFunctor_map_of f

-- Faithfulness: Kleisli arrows of the lifted monad are determined by their underlying arrows.
example : Λ.underlyingKleisliFunctor.Faithful := Λ.underlyingKleisliFunctor_faithful

example {A B : Kleisli Λ.liftMonadToCoalgebra} (f g : A ⟶ B) (h : f.of.f = g.of.f) : f = g :=
  Λ.underlyingKleisliFunctor.map_injective (Kleisli.hom_ext h)

-- Both comparison isomorphisms, with their inverse components.
example (A : G.Coalgebra) : (Λ.underlyingToKleisliIso.hom.app A).of = T.η.app A.A := rfl

example (A : G.Coalgebra) : (Λ.underlyingToKleisliIso.inv.app A).of = T.η.app A.A := rfl

example (A : Kleisli Λ.liftMonadToCoalgebra) :
    Λ.underlyingFromKleisliIso.hom.app A = 𝟙 (T.obj A.of.A) := rfl

example (A : Kleisli Λ.liftMonadToCoalgebra) :
    Λ.underlyingFromKleisliIso.inv.app A = 𝟙 (T.obj A.of.A) := rfl

-- Co-Kleisli arrows of the lifted comonad are the compatible arrows `G A ⟶ B`.
example (A B : Cokleisli Λ.liftComonadToAlgebra) (f : A ⟶ B) :
    (Λ.cokleisliHomEquiv A B f).1 = f.of.f := rfl

example (A B : Cokleisli Λ.liftComonadToAlgebra)
    (p : {p : G.obj A.of.A ⟶ B.of.A // Λ.IsAlgebraCompatible A.of B.of p}) :
    ((Λ.cokleisliHomEquiv A B).symm p).of.f = p.1 := rfl

example (A : Cokleisli Λ.liftComonadToAlgebra) :
    Λ.cokleisliHomEquiv A A (𝟙 A) = ⟨G.ε.app A.of.A, Λ.isAlgebraCompatible_counit A.of⟩ := rfl

example {A B D : Cokleisli Λ.liftComonadToAlgebra} (f : A ⟶ B) (g : B ⟶ D) :
    (Λ.cokleisliHomEquiv A D (f ≫ g)).1 =
      (G.δ.app A.of.A ≫ G.map (Λ.cokleisliHomEquiv A B f).1) ≫ (Λ.cokleisliHomEquiv B D g).1 :=
  rfl

example {A B D : T.Algebra} {p : G.obj A.A ⟶ B.A} {q : G.obj B.A ⟶ D.A}
    (hp : Λ.IsAlgebraCompatible A B p) (hq : Λ.IsAlgebraCompatible B D q) :
    Λ.IsAlgebraCompatible A D (G.δ.app A.A ≫ G.map p ≫ q) :=
  hp.cokleisli_comp hq

example (A : Cokleisli Λ.liftComonadToAlgebra) :
    (Λ.underlyingCokleisliFunctor.obj A).of = A.of.A :=
  Λ.underlyingCokleisliFunctor_obj_of A

example {A B : Cokleisli Λ.liftComonadToAlgebra} (f : A ⟶ B) :
    (Λ.underlyingCokleisliFunctor.map f).of = f.of.f :=
  Λ.underlyingCokleisliFunctor_map_of f

example : Λ.underlyingCokleisliFunctor.Faithful := Λ.underlyingCokleisliFunctor_faithful

example {A B : Cokleisli Λ.liftComonadToAlgebra} (f g : A ⟶ B) (h : f.of.f = g.of.f) : f = g :=
  Λ.underlyingCokleisliFunctor.map_injective (Cokleisli.hom_ext h)

example (A : T.Algebra) : (Λ.underlyingToCokleisliIso.hom.app A).of = G.ε.app A.A := rfl

example (A : T.Algebra) : (Λ.underlyingToCokleisliIso.inv.app A).of = G.ε.app A.A := rfl

example (A : Cokleisli Λ.liftComonadToAlgebra) :
    Λ.underlyingFromCokleisliIso.hom.app A = 𝟙 (G.obj A.of.A) := rfl

example (A : Cokleisli Λ.liftComonadToAlgebra) :
    Λ.underlyingFromCokleisliIso.inv.app A = 𝟙 (G.obj A.of.A) := rfl

end Generic

section WriterEnvironment

universe u

private def writerFunctor : Type u ⥤ Type u where
  obj X := ℕ × X
  map f := ↾fun p => (p.1, f p.2)

private def writerMonad : Monad (Type u) where
  toFunctor := writerFunctor
  η :=
    { app X := ↾fun x => (0, x)
      naturality _ _ f := by ext x; rfl }
  μ :=
    { app X := ↾fun p => (p.1 + p.2.1, p.2.2)
      naturality _ _ f := by ext x; rfl }
  assoc X := by
    ext p
    rcases p with ⟨n, m, k, x⟩
    change (n + (m + k), x) = ((n + m) + k, x)
    rw [Nat.add_assoc]
  left_unit X := by
    ext p
    rcases p with ⟨n, x⟩
    change (0 + n, x) = (n, x)
    rw [Nat.zero_add]
  right_unit X := by
    ext p
    rcases p with ⟨n, x⟩
    change (n + 0, x) = (n, x)
    rw [Nat.add_zero]

private def environmentFunctor (E : Type u) : Type u ⥤ Type u where
  obj X := E × X
  map f := ↾fun p => (p.1, f p.2)

private def environmentComonad (E : Type u) : Comonad (Type u) where
  toFunctor := environmentFunctor E
  ε :=
    { app X := ↾fun p => p.2
      naturality _ _ f := by ext x; rfl }
  δ :=
    { app X := ↾fun p => (p.1, p)
      naturality _ _ f := by ext x; rfl }
  coassoc X := by ext p; rfl
  left_counit X := by ext p; rfl
  right_counit X := by ext p; rfl

private def writerEnvironmentLaw (E : Type u) :
    MixedDistributiveLaw writerMonad (environmentComonad E) where
  app X := ↾fun p => (p.2.1, p.1, p.2.2)
  naturality _ _ f := by ext p; rfl
  app_η X := by ext p; rfl
  app_μ X := by ext p; rfl
  app_ε X := by ext p; rfl
  app_δ X := by ext p; rfl

end WriterEnvironment

private abbrev law := writerEnvironmentLaw Bool

example : law.toNatTrans.app PUnit (3, true, PUnit.unit) = (true, 3, PUnit.unit) := rfl

-- Discarding the writer effect, `(n, (e, x)) ↦ (e, (0, x))`, is a natural transformation
-- `G ⋙ T ⟶ T ⋙ G`. It satisfies the unit, multiplication and comultiplication laws but not the
-- counit law `Λ_X ≫ ε_{T X} = T ε_X`, so it is the transformation of no mixed distributive law.
private def forgetEffect :
    (environmentComonad Bool).toFunctor ⋙ writerMonad.toFunctor ⟶
      writerMonad.toFunctor ⋙ (environmentComonad Bool).toFunctor where
  app X := ↾fun p => (p.2.1, 0, p.2.2)
  naturality _ _ f := by ext p; rfl

example (X : Type) :
    writerMonad.η.app ((environmentComonad Bool).obj X) ≫ forgetEffect.app X =
      (environmentComonad Bool).map (writerMonad.η.app X) := by
  ext p; rfl

example (X : Type) :
    writerMonad.μ.app ((environmentComonad Bool).obj X) ≫ forgetEffect.app X =
      writerMonad.map (forgetEffect.app X) ≫ forgetEffect.app (writerMonad.obj X) ≫
        (environmentComonad Bool).map (writerMonad.μ.app X) := by
  ext p; rfl

example (X : Type) :
    forgetEffect.app X ≫ (environmentComonad Bool).δ.app (writerMonad.obj X) =
      writerMonad.map ((environmentComonad Bool).δ.app X) ≫
        forgetEffect.app ((environmentComonad Bool).obj X) ≫
          (environmentComonad Bool).map (forgetEffect.app X) := by
  ext p; rfl

example : ¬ ∃ Λ : MixedDistributiveLaw writerMonad (environmentComonad Bool),
    Λ.toNatTrans = forgetEffect := by
  rintro ⟨Λ, hΛ⟩
  have h := Λ.app_ε PUnit.{1}
  rw [hΛ] at h
  have h' := congrArg (fun f => (f (1, true, PUnit.unit)).1) h
  have h'' : (0 : ℕ) = 1 := h'
  exact Nat.zero_ne_one h''

-- The natural numbers colored by `Bool`, with the addition action and the color coaction.
private def coloredAlgebra : writerMonad.Algebra where
  A := ℕ × Bool
  a := ↾fun p => (p.1 + p.2.1, p.2.2)
  unit := by
    apply ConcreteCategory.hom_ext
    intro p
    rcases p with ⟨n, b⟩
    change (0 + n, b) = (n, b)
    rw [Nat.zero_add]
  assoc := by
    apply ConcreteCategory.hom_ext
    intro p
    rcases p with ⟨n, m, k, b⟩
    change ((n + m) + k, b) = (n + (m + k), b)
    rw [Nat.add_assoc]

private def coloredCoalgebra : (environmentComonad Bool).Coalgebra where
  A := ℕ × Bool
  a := ↾fun p => (p.2, p)
  counit := by ext p; rfl
  coassoc := by ext p; rfl

-- The lifted comonad adds the writer effect inside the environment.
example :
    (law.liftComonadToAlgebra.obj coloredAlgebra).a (3, true, 5, false) = (true, 8, false) :=
  rfl

example : (law.liftComonadToAlgebra.ε.app coloredAlgebra).f (true, 5, false) = (5, false) :=
  rfl

example :
    (law.liftComonadToAlgebra.δ.app coloredAlgebra).f (true, 5, false) =
      (true, true, 5, false) :=
  rfl

-- The lifted monad records the color read by the coaction outside the writer effect.
example :
    (law.liftMonadToCoalgebra.obj coloredCoalgebra).a (3, 5, true) = (true, 3, 5, true) :=
  rfl

example : (law.liftMonadToCoalgebra.η.app coloredCoalgebra).f (5, true) = (0, 5, true) := rfl

example : (law.liftMonadToCoalgebra.μ.app coloredCoalgebra).f (2, 3, 5, true) = (5, 5, true) :=
  rfl

-- The writer multiplication is not injective, so the writer monad is not idempotent.
example : ¬ Function.Injective (writerMonad.μ.app PUnit) := by
  intro h
  have h' := h (a₁ := (1, 0, PUnit.unit)) (a₂ := (0, 1, PUnit.unit)) rfl
  have h'' := congrArg Prod.fst h'
  exact Nat.one_ne_zero h''

-- The environment comultiplication misses unequal successive environments, so the environment
-- comonad is not idempotent.
example : ¬ Function.Surjective ((environmentComonad Bool).δ.app PUnit) := by
  intro h
  obtain ⟨⟨e, x⟩, hx⟩ := h (true, false, PUnit.unit)
  have he₁ : e = true := congrArg Prod.fst hx
  have he₂ : e = false := congrArg (fun p => p.2.1) hx
  have : true = false := he₁.symm.trans he₂
  cases this

private def coloredBialgebra : law.liftComonadToAlgebra.Coalgebra :=
  ofStructures law (ℕ × Bool) coloredAlgebra.a coloredCoalgebra.a coloredAlgebra.unit
    coloredAlgebra.assoc coloredCoalgebra.counit coloredCoalgebra.coassoc (by ext p; rfl)

example : (law.coalgebraToAlgebra.obj coloredBialgebra).a.f (3, 5, true) = (8, true) := rfl

example : (law.coalgebraToAlgebra.obj coloredBialgebra).A.a (5, true) = (true, 5, true) := rfl

example :
    (law.algebraToCoalgebra.obj (law.coalgebraToAlgebra.obj coloredBialgebra)).a.f (5, true) =
      (true, 5, true) :=
  rfl

example :
    (law.coalgebraEquivAlgebra.unitIso.hom.app coloredBialgebra).f.f (5, true) = (5, true) :=
  rfl

-- Parity is a coalgebra structure on the same carrier, but it is not compatible with addition:
-- it underlies no algebra morphism into the lifted algebra, so it is the coaction of no
-- coalgebra of the lifted comonad on the colored algebra.
private def parityCoalgebra : (environmentComonad Bool).Coalgebra where
  A := ℕ × Bool
  a := ↾fun p => (p.1 % 2 == 0, p)
  counit := by ext p; rfl
  coassoc := by ext p; rfl

example (f : coloredAlgebra ⟶ law.liftComonadToAlgebra.obj coloredAlgebra) :
    f.f ≠ parityCoalgebra.a := by
  intro hf
  have h := congrArg (fun g => g (1, 0, true)) f.h
  rw [hf] at h
  have h' : (true, 1, true) = (false, 1, true) := h
  cases h'

-- Kleisli arrows of the lifted monad on the colored coalgebra.
private abbrev coloredKleisli : Kleisli law.liftMonadToCoalgebra :=
  Kleisli.mk _ coloredCoalgebra

private def writerOperationMap (r k : ℕ) :
    coloredCoalgebra.A ⟶ writerMonad.obj coloredCoalgebra.A :=
  ↾fun p => (r, p.1 + k, p.2)

private def writerOperation (r k : ℕ) : coloredKleisli ⟶ coloredKleisli :=
  (law.kleisliHomEquiv _ _).symm
    ⟨writerOperationMap r k, by
      change law.IsCoalgebraCompatible coloredCoalgebra coloredCoalgebra
        (writerOperationMap r k)
      ext p; rfl⟩

example : (law.kleisliHomEquiv _ _ (writerOperation 3 2)).1 = writerOperationMap 3 2 := rfl

private def flipsColorOperationMap :
    coloredCoalgebra.A ⟶ writerMonad.obj coloredCoalgebra.A :=
  ↾fun p => (0, p.1, !p.2)

-- An arrow that changes the color fails the compatibility equation.
example : ¬ law.IsCoalgebraCompatible coloredCoalgebra coloredCoalgebra
    flipsColorOperationMap := by
  intro h
  have h' := congrArg (fun f : coloredCoalgebra.A ⟶
      (environmentComonad Bool).obj (writerMonad.obj coloredCoalgebra.A) => f (0, true)) h
  have he : true = false := congrArg Prod.fst h'
  cases he

example : (law.underlyingKleisliFunctor.map (writerOperation 3 2)).of (10, false) =
    (3, 12, false) := rfl

example :
    (law.underlyingKleisliFunctor.map (writerOperation 3 2 ≫ writerOperation 4 5)).of
      (10, false) = (7, 17, false) := rfl

-- Kleisli composition adds the writer effects and composes the carrier translations.
example (r k s l : ℕ) :
    (law.underlyingKleisliFunctor.map (writerOperation r k ≫ writerOperation s l)).of =
      writerOperationMap (r + s) (k + l) := by
  ext p
  rcases p with ⟨n, b⟩
  change (r + s, (n + k) + l, b) = (r + s, n + (k + l), b)
  rw [Nat.add_assoc]

example : writerOperation 0 0 = 𝟙 coloredKleisli := by
  apply Kleisli.hom_ext
  apply Comonad.Coalgebra.Hom.ext
  ext p
  rcases p with ⟨n, b⟩
  change (0, n + 0, b) = (0, n, b)
  rw [Nat.add_zero]

-- The identity Kleisli arrows are the units `x ↦ (0, x)`.
example : (law.underlyingToKleisliIso.hom.app coloredCoalgebra).of (5, true) = (0, 5, true) :=
  rfl

example : law.underlyingFromKleisliIso.inv.app coloredKleisli (3, 5, true) = (3, 5, true) := rfl

-- Co-Kleisli arrows of the lifted comonad on the colored algebra.
private abbrev coloredCokleisli : Cokleisli law.liftComonadToAlgebra :=
  Cokleisli.mk _ coloredAlgebra

private def offsetOperatorMap (r s : ℕ) :
    (environmentComonad Bool).obj coloredAlgebra.A ⟶ coloredAlgebra.A :=
  ↾fun p => (p.2.1 + if p.1 then r else s, p.2.2)

private def offsetOperator (r s : ℕ) : coloredCokleisli ⟶ coloredCokleisli :=
  (law.cokleisliHomEquiv _ _).symm
    ⟨offsetOperatorMap r s, by
      change law.IsAlgebraCompatible coloredAlgebra coloredAlgebra (offsetOperatorMap r s)
      ext p
      rcases p with ⟨n, e, k, b⟩
      change (n + (k + if e then r else s), b) =
        ((n + k) + if e then r else s, b)
      rw [Nat.add_assoc]⟩

example : (law.cokleisliHomEquiv _ _ (offsetOperator 2 3)).1 = offsetOperatorMap 2 3 := rfl

private def doublesOperatorMap :
    (environmentComonad Bool).obj coloredAlgebra.A ⟶ coloredAlgebra.A :=
  ↾fun p => (2 * p.2.1, p.2.2)

-- Doubling the carrier does not commute with the addition action.
example : ¬ law.IsAlgebraCompatible coloredAlgebra coloredAlgebra doublesOperatorMap := by
  intro h
  have h' := congrArg (fun f : writerMonad.obj
      ((environmentComonad Bool).obj coloredAlgebra.A) ⟶ coloredAlgebra.A =>
    f (1, true, 0, false)) h
  have hn : (1 : ℕ) = 2 := congrArg Prod.fst h'
  exact (by decide : (1 : ℕ) ≠ 2) hn

example : (law.underlyingCokleisliFunctor.map (offsetOperator 2 3)).of (true, 5, false) =
    (7, false) := rfl

example : (law.underlyingCokleisliFunctor.map (offsetOperator 2 3)).of (false, 5, true) =
    (8, true) := rfl

example :
    (law.underlyingCokleisliFunctor.map (offsetOperator 2 3 ≫ offsetOperator 4 6)).of
      (true, 5, false) = (11, false) := rfl

-- Co-Kleisli composition supplies the same environment to both arrows.
example (r s r' s' : ℕ) :
    (law.underlyingCokleisliFunctor.map (offsetOperator r s ≫ offsetOperator r' s')).of =
      offsetOperatorMap (r + r') (s + s') := by
  ext p
  rcases p with ⟨e, n, b⟩
  change ((n + if e then r else s) + if e then r' else s', b) =
    (n + if e then r + r' else s + s', b)
  cases e <;> simp [Nat.add_assoc]

example : offsetOperator 0 0 = 𝟙 coloredCokleisli := by
  apply Cokleisli.hom_ext
  apply Monad.Algebra.Hom.ext
  ext p
  rcases p with ⟨e, n, b⟩
  change (n + if e then 0 else 0, b) = (n, b)
  cases e <;> simp

-- The identity co-Kleisli arrows are the counits `(e, x) ↦ x`.
example : (law.underlyingToCokleisliIso.hom.app coloredAlgebra).of (true, 5, false) =
    (5, false) := rfl

example : law.underlyingFromCokleisliIso.hom.app coloredCokleisli (true, 5, false) =
    (true, 5, false) := rfl

end MixedDistributiveLawTests
