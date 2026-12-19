/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteImageCoefficientCategory
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Actual parameter families and their original arrow product

The native product functor maps an actual coefficient family Phi to Phi
times the identity on original module arrows. It retains arbitrary family
natural transformations through native NatTrans.prod.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor

namespace ModuleCat

universe uS uR uA v w vA
variable (S : Type uS) (R : Type uR) [Ring S] [Ring R]
  {A : Type uA} [Category.{vA} A]

/-- **The parameter-family product functor is built from the actual native product functor.**
For rings $S,R$, independent parameter category $A$, and the full category $P$
of structural finite-image coefficients $\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$,
an actual $\Phi:A\to P$ is sent to $\Phi\times\mathrm{Id}$ on the original arrow category.
Native identity, constant and product functors retain all family morphisms.

Source: derived here.
-/
def actualFiniteImageFamilyParameterFunctor :
    (A ⥤ ActualFiniteImageCoefficient.{uS, uR, v, w} (S := S) (R := R)) ⥤
      (A × Arrow (ModuleCat.{v} S) ⥤
        ActualFiniteImageCoefficient.{uS, uR, v, w} (S := S) (R := R) ×
          Arrow (ModuleCat.{v} S)) :=
  (𝟭 (A ⥤ ActualFiniteImageCoefficient (S := S) (R := R))).prod'
      ((Functor.const (A ⥤ ActualFiniteImageCoefficient (S := S) (R := R))).obj
        (𝟭 (Arrow (ModuleCat.{v} S)))) ⋙
    prodFunctor (A := A) (B := ActualFiniteImageCoefficient (S := S) (R := R))
      (C := Arrow (ModuleCat.{v} S)) (D := Arrow (ModuleCat.{v} S))

/-- **Each actual parameter-family object keeps the identity on original arrows.**
For the fixed rings and category $A$, an actual family $\Phi:A\to P$ is sent
to the original product $\Phi\times\mathrm{Id}$, with no parameter replacement
or change of the original module-arrow object.

Fix rings $S,R$, an independent parameter category $A$, and the full native
category $P$ of actual $\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficients preserving
every cospan limit and span colimit. Parameter families are actual functors $A\to P$.

Source: derived here.
-/
@[simp]
theorem actualFiniteImageFamilyParameterFunctor_obj
    (Φ : A ⥤ ActualFiniteImageCoefficient.{uS, uR, v, w} (S := S) (R := R)) :
    (actualFiniteImageFamilyParameterFunctor (S := S) (R := R) (A := A)).obj Φ =
      Φ.prod (𝟭 (Arrow (ModuleCat.{v} S))) :=
  rfl

/-- **Every family transformation is retained as its native original-arrow product.**
For actual $\Phi,\Psi:A\to P$ and arbitrary $\nu:\Phi\to\Psi$, the parameter product
maps $\nu$ to $\nu\times\mathrm{id}$ on the unchanged arrow category. No component
of the family transformation is assumed invertible.

Fix rings $S,R$, an independent parameter category $A$, and the full native
category $P$ of actual $\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficients preserving
every cospan limit and span colimit. Parameter families are actual functors $A\to P$.

Source: derived here.
-/
theorem actualFiniteImageFamilyParameterFunctor_map
    (Φ Ψ : A ⥤ ActualFiniteImageCoefficient.{uS, uR, v, w} (S := S) (R := R))
    (ν : Φ ⟶ Ψ) :
    (actualFiniteImageFamilyParameterFunctor (S := S) (R := R) (A := A)).map ν =
      ν.prod (𝟙 (𝟭 (Arrow (ModuleCat.{v} S)))) :=
  rfl

end ModuleCat
