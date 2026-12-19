/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda

/-!
# **Representing-object maps on injective Coyoneda cocycles**

Let $C$ be abelian, $I$ an actual injective resolution of $Y$, and $n\in\mathbb N$.
The group $Z_X^n(I)$ consists of morphisms $c:X\to I^n$ with $d_I^n c=0$. An
arbitrary representing-object map $g:X'\to X$ acts by $c\mapsto cg$, preserving
the actual cocycle condition. These maps retain identity, composition and the
original cocycle inclusions in the short complex of $\operatorname{Hom}_C(X,I)$.

Write $K_X^n=Z_X^n(I)$, $i_X^n:K_X^n\to\operatorname{Hom}_C(X,I^n)$ for its
inclusion and $S_X^n$ for that short complex. The map $a_g:S_X^n\to S_{X'}^n$
comes from the native additive Coyoneda coefficient transformation.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.DerivedCoyoneda

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X X' X'' Y : C} (I : InjectiveResolution Y) (n : ℕ)

/-- **Actual Coyoneda source coefficient.**
Let $C$ be abelian, $I$ an actual injective resolution of $Y$, and $n\in\mathbb N$. Write
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$ and $F_X=\operatorname{Hom}_C(X,-)$. A source map is
$g:X'\to X$.

 In an abelian category $C$, a map
$g:X'\to X$ induces the native natural transformation
$\operatorname{Hom}_C(X,-)\to\operatorname{Hom}_C(X',-)$ by precomposition.

Source: derived here. -/
def sourceCoefficient (g : X' ⟶ X) :
    preadditiveCoyoneda.obj (op X) ⟶ preadditiveCoyoneda.obj (op X') :=
  preadditiveCoyoneda.map g.op

/-- **Original coefficient value.**
Let $C$ be abelian, $I$ an actual injective resolution of $Y$, and $n\in\mathbb N$. Write
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$ and $F_X=\operatorname{Hom}_C(X,-)$. A source map is
$g:X'\to X$.

 For $g:X'\to X$ and $c:X\to Z$ in the
abelian category $C$, the actual coefficient component sends $c$ to $g\,;c$.

Source: derived here. -/
@[simp]
theorem sourceCoefficient_apply (g : X' ⟶ X) (Z : C) (c : X ⟶ Z) :
    (sourceCoefficient g).app Z c = g ≫ c := rfl

/-- **Source map on actual injective cocycles.**
Let $C$ be abelian, $I$ an actual injective resolution of $Y$, and $n\in\mathbb N$. Write
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$ and $F_X=\operatorname{Hom}_C(X,-)$. A source map is
$g:X'\to X$.

 For an actual injective
resolution $I$ of $Y$ and $g:X'\to X$, precomposition gives
$k_g:Z_X^n(I)\to Z_{X'}^n(I)$, with the original outgoing differential of $I$.

Source: derived here. -/
def sourceCocycleMap (g : X' ⟶ X) : cocyclesObj X I n ⟶ cocyclesObj X' I n :=
  AddCommGrpCat.ofHom
    { toFun := fun c => ⟨g ≫ c.val, by
        have hc : c.val ≫ I.cocomplex.d n (n + 1) = 0 := c.property
        change (g ≫ c.val) ≫ I.cocomplex.d n (n + 1) = 0
        rw [Category.assoc, hc, CategoryTheory.Limits.comp_zero]⟩
      map_zero' := by
        apply Subtype.ext
        exact CategoryTheory.Limits.comp_zero
      map_add' := fun c c' => by
        apply Subtype.ext
        exact CategoryTheory.Preadditive.comp_add _ _ _ _ _ _ }

/-- **Actual cocycle source value.**
Let $C$ be abelian, $I$ an actual injective resolution of $Y$, and $n\in\mathbb N$. Write
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$ and $F_X=\operatorname{Hom}_C(X,-)$. A source map is
$g:X'\to X$.

 For $c\in Z_X^n(I)$ and $g:X'\to X$,
the actual subgroup map has underlying morphism $g\,;c$.

Source: derived here. -/
@[simp]
theorem sourceCocycleMap_val (g : X' ⟶ X) (c : cocyclesObj X I n) :
    (sourceCocycleMap I n g c).val = g ≫ c.val := rfl

/-- **Source short-complex map.**
Let $C$ be abelian, $I$ an actual injective resolution of $Y$, and $n\in\mathbb N$. Write
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$ and $F_X=\operatorname{Hom}_C(X,-)$. A source map is
$g:X'\to X$.

 For $g:X'\to X$ and the given resolution
$I$, the native coefficient map on $I$ induces the actual map
$a_g:S_X^n\to S_{X'}^n$.

Source: derived here. -/
def sourceShortComplexMap (g : X' ⟶ X) : (mappedCocomplex X I).sc n ⟶
    (mappedCocomplex X' I).sc n :=
  (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{v} (ComplexShape.up ℕ) n).map
    (((sourceCoefficient g).mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex)

/-- **Original cocycle inclusion square.**
Let $C$ be abelian, $I$ an actual injective resolution of $Y$, and $n\in\mathbb N$. Write
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$ and $F_X=\operatorname{Hom}_C(X,-)$. A source map is
$g:X'\to X$.

 For the actual source map
$g:X'\to X$, one has $k_g\,;i_{X'}^n=i_X^n\,;a_g^2$, retaining both original
cocycle inclusions.

Source: derived here. -/
@[reassoc]
theorem sourceCocycleMap_commi (g : X' ⟶ X) :
    sourceCocycleMap I n g ≫ cocycleInclusion X' I n =
      cocycleInclusion X I n ≫ (sourceShortComplexMap I n g).τ₂ := by
  apply AddCommGrpCat.hom_ext
  ext c
  rfl

/-- **Identity on actual cocycles.**
Let $C$ be abelian, $I$ an actual injective resolution of $Y$, and $n\in\mathbb N$. Write
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$ and $F_X=\operatorname{Hom}_C(X,-)$. A source map is
$g:X'\to X$.

 For the actual resolution $I$ in an
abelian category $C$, precomposition by $1_X$ is the identity on $Z_X^n(I)$.

Source: derived here. -/
@[simp]
theorem sourceCocycleMap_id : sourceCocycleMap I n (𝟙 X) = 𝟙 _ := by
  apply AddCommGrpCat.hom_ext
  ext c
  apply Subtype.ext
  exact Category.id_comp _

/-- **Original composition of cocycle source maps.**
Let $C$ be abelian, $I$ an actual injective resolution of $Y$, and $n\in\mathbb N$. Write
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$ and $F_X=\operatorname{Hom}_C(X,-)$. A source map is
$g:X'\to X$.

 For $g:X'\to X$ and
$h:X''\to X'$, the actual subgroup maps satisfy $k_{h\,;g}=k_g\,;k_h$.

Source: derived here. -/
theorem sourceCocycleMap_comp (g : X' ⟶ X) (h : X'' ⟶ X') :
    sourceCocycleMap I n (h ≫ g) = sourceCocycleMap I n g ≫ sourceCocycleMap I n h := by
  apply AddCommGrpCat.hom_ext
  ext c
  apply Subtype.ext
  exact Category.assoc _ _ _

/-- **Additive source map on cocycles.**
Let $C$ be abelian, $I$ an actual injective resolution of $Y$, and $n\in\mathbb N$. Write
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$ and $F_X=\operatorname{Hom}_C(X,-)$. A source map is
$g:X'\to X$.

 For parallel $g,h:X'\to X$ and the
actual resolution $I$, precomposition preserves their sum on every cocycle.

Source: derived here. -/
theorem sourceCocycleMap_add (g h : X' ⟶ X) :
    sourceCocycleMap I n (g + h) = sourceCocycleMap I n g + sourceCocycleMap I n h := by
  apply AddCommGrpCat.hom_ext
  ext c
  apply Subtype.ext
  exact CategoryTheory.Preadditive.add_comp _ _ _ _ _ _

end CategoryTheory.DerivedCoyoneda
