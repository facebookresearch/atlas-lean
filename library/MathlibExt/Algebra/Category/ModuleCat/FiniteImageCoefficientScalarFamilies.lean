/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteImageCoefficientRangeFamilyCategory
public import MathlibExt.Algebra.Category.ModuleCat.FiniteImageCoefficientQuotientFamilyCategory
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Actual scalar natural transformations on finite-image coefficient families

Native scalar multiples of functor-category identities give actual coefficient
morphisms. They are natural on the full coefficient category, so the original
range and quotient family comparisons apply to arbitrary scalar multiples.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe uS uR v w
variable (S : Type uS) (R : Type uR) [Ring S] [Ring R]

/-- **A native scalar multiple of the identity is an actual coefficient morphism.**
For rings $S,R$, an actual finite-image coefficient
$F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ and $n\in\mathbb N$, the native functor-category
map $n\,\mathrm{id}_F$ is retained by full-subcategory homMk. No coefficient
invertibility or new naturality factory is assumed.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.

Source: derived here.
-/
def actualFiniteImageCoefficientScalar (n : ℕ)
    (F : ActualFiniteImageCoefficient.{uS, uR, v, w} (S := S) (R := R)) : F ⟶ F :=
  ObjectProperty.homMk (n • (𝟙 F.obj))

/-- **The actual scalar coefficient component is the native original module scalar map.**
For the same rings, coefficient $F$, scalar $n$ and original $M\in\mathsf{Mod}_S^v$,
the component of the retained coefficient morphism is $n\,\mathrm{id}_{FM}$.
Its original module carrier and coefficient action are unchanged.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.

Source: derived here.
-/
@[simp]
theorem actualFiniteImageCoefficientScalar_app (n : ℕ)
    (F : ActualFiniteImageCoefficient.{uS, uR, v, w} (S := S) (R := R))
    (M : ModuleCat.{v} S) :
    (actualFiniteImageCoefficientScalar (S := S) (R := R) n F).hom.app M =
      n • (𝟙 (F.obj.obj M)) :=
  rfl

/-- **Native scalar coefficient morphisms are natural over the full actual coefficient category.**
For rings $S,R$ and $n\in\mathbb N$, let $P$ be the full category of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficients preserving every cospan limit and span
colimit. Native preadditive laws make $F\mapsto n\,\mathrm{id}_F$ a transformation
of $\mathrm{Id}_P$, retaining every actual coefficient natural transformation.

Source: derived here.
-/
def actualFiniteImageCoefficientScalarFamily (n : ℕ) :
    𝟭 (ActualFiniteImageCoefficient.{uS, uR, v, w} (S := S) (R := R)) ⟶
      𝟭 (ActualFiniteImageCoefficient.{uS, uR, v, w} (S := S) (R := R)) where
  app F := actualFiniteImageCoefficientScalar (S := S) (R := R) n F
  naturality {F G} θ := by
    apply (actualFiniteImageCoefficientForget (S := S) (R := R)).map_injective
    change θ.hom ≫ (n • (𝟙 G.obj)) = (n • (𝟙 F.obj)) ≫ θ.hom
    simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp,
      Category.comp_id, Category.id_comp]

end ModuleCat
