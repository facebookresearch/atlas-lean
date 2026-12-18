/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoyonedaSourceCocycles

/-!
# **Native Ext homology data under representing-object maps**

Let $C$ be abelian with Ext groups in its hom-set universe. For an actual
injective resolution $I$ of $Y$ and $n\in\mathbb N$, the existing Ext homology data
has cycles $Z_X^n(I)$ and homology $\operatorname{Ext}^n_C(X,Y)$. Precomposition
by $g:X'\to X$ maps these data to the corresponding data for $X'$. The cycle map
is the actual subgroup map $c\mapsto g\,;c$; the homology map is native Ext
precomposition by $\operatorname{mk}_0(g)$.

Write $S_X^n$ for the short complex of $\operatorname{Hom}_C(X,I)$, $h_X$ for its
existing left-homology data and $a_g:S_X^n\to S_{X'}^n$ for the actual native
coefficient map. The compatibility below is constructed from the original
kernel inclusion and the native cocycle-to-Ext law; it is not a supplied
homology-map premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.DerivedCoyoneda

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C]
variable {X X' Y : C} (I : InjectiveResolution Y) (n : ℕ)

/-- **Original Ext source map.**
Let $C$ be abelian with Ext in its hom-set universe, $I$ an actual injective resolution of $Y$,
and $n\in\mathbb N$. Write $h_X$ for the existing Ext left-homology data of the short complex
$S_X^n$ of $F_XI$, where $F_X=\operatorname{Hom}_C(X,-)$.

 In an abelian category $C$ with Ext in its
hom-set universe, $g:X'\to X$ gives the native additive map
$\operatorname{Ext}^n(X,Y)\to\operatorname{Ext}^n(X',Y)$ by
$\alpha\mapsto\operatorname{mk}_0(g)\,;\alpha$.

Source: derived here. -/
def sourceExtMap (g : X' ⟶ X) :
    AddCommGrpCat.of (Abelian.Ext X Y n) ⟶ AddCommGrpCat.of (Abelian.Ext X' Y n) :=
  ((Abelian.extFunctor (C := C) n).map g.op).app Y

/-- **Actual cocycle-to-Ext source square.**
Let $C$ be abelian with Ext in its hom-set universe, $I$ an actual injective resolution of $Y$,
and $n\in\mathbb N$. Write $h_X$ for the existing Ext left-homology data of the short complex
$S_X^n$ of $F_XI$, where $F_X=\operatorname{Hom}_C(X,-)$.

 For the given injective resolution
$I$ of $Y$ and $g:X'\to X$, the original projection to Ext commutes with
precomposition on the actual cocycle subgroup.

Source: derived here. -/
@[reassoc]
theorem sourceCocycleMap_commπ (g : X' ⟶ X) :
    cocycleToExt X I n ≫ sourceExtMap n g = sourceCocycleMap I n g ≫ cocycleToExt X' I n := by
  apply AddCommGrpCat.hom_ext
  ext c
  have hc : c.val ≫ I.cocomplex.d n (n + 1) = 0 := c.property
  change (Abelian.Ext.mk₀ g).comp (I.extMk c.val (n + 1) rfl hc) (zero_add n) =
    I.extMk (g ≫ c.val) (n + 1) rfl _
  exact I.mk₀_comp_extMk c.val (n + 1) rfl hc g

/-- **Actual source map of Ext left-homology data.**
Let $C$ be abelian with Ext in its hom-set universe, $I$ an actual injective resolution of $Y$,
and $n\in\mathbb N$. Write $h_X$ for the existing Ext left-homology data of the short complex
$S_X^n$ of $F_XI$, where $F_X=\operatorname{Hom}_C(X,-)$.

 For $g:X'\to X$ and
the actual injective resolution $I$, the native short-complex map $a_g$ has
cycle map $k_g$ and Ext map given by precomposition with $\operatorname{mk}_0(g)$.
All three structure equations are earned from the original maps.

Source: derived here. -/
def sourceHomologyMapData (g : X' ⟶ X) : ShortComplex.LeftHomologyMapData
    (sourceShortComplexMap I n g) (homologyDataExt X I n) (homologyDataExt X' I n) where
  φK := sourceCocycleMap I n g
  φH := sourceExtMap n g
  commi := sourceCocycleMap_commi I n g
  commf' := by
    let h₁ := homologyDataExt X I n
    let h₂ := homologyDataExt X' I n
    let φ := sourceShortComplexMap I n g
    letI : Mono h₂.i := ⟨fun _ _ => Fork.IsLimit.hom_ext h₂.hi⟩
    have hi : sourceCocycleMap I n g ≫ h₂.i = h₁.i ≫ φ.τ₂ :=
      sourceCocycleMap_commi I n g
    apply (cancel_mono h₂.i).1
    change (h₁.f' ≫ sourceCocycleMap I n g) ≫ h₂.i = (φ.τ₁ ≫ h₂.f') ≫ h₂.i
    calc
      _ = h₁.f' ≫ (sourceCocycleMap I n g ≫ h₂.i) := Category.assoc _ _ _
      _ = h₁.f' ≫ (h₁.i ≫ φ.τ₂) := by rw [hi]
      _ = (h₁.f' ≫ h₁.i) ≫ φ.τ₂ := (Category.assoc _ _ _).symm
      _ = ((mappedCocomplex X I).sc n).f ≫ φ.τ₂ := by rw [h₁.f'_i]
      _ = φ.τ₁ ≫ ((mappedCocomplex X' I).sc n).f := φ.comm₁₂.symm
      _ = φ.τ₁ ≫ (h₂.f' ≫ h₂.i) := by rw [h₂.f'_i]
      _ = _ := (Category.assoc _ _ _).symm
  commπ := sourceCocycleMap_commπ I n g

/-- **Given-resolution Ext homology source square.**
Let $C$ be abelian with Ext in its hom-set universe, $I$ an actual injective resolution of $Y$,
and $n\in\mathbb N$. Write $h_X$ for the existing Ext left-homology data of the short complex
$S_X^n$ of $F_XI$, where $F_X=\operatorname{Hom}_C(X,-)$.

 In the same abelian
category, the actual coefficient map on $\operatorname{Hom}_C(X,I)$ retains the
existing homology-to-Ext charts for $X$ and $X'$.

Source: derived here. -/
@[reassoc]
theorem sourceHomologyMap_comm (g : X' ⟶ X) :
    HomologicalComplex.homologyMap
        (((sourceCoefficient g).mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex) n ≫
        (homologyDataExt X' I n).homologyIso.hom =
      (homologyDataExt X I n).homologyIso.hom ≫ sourceExtMap n g :=
  (sourceHomologyMapData I n g).homologyMap_comm

/-- **Original given-resolution source homology map.**
Let $C$ be abelian with Ext in its hom-set universe, $I$ an actual injective resolution of $Y$,
and $n\in\mathbb N$. Write $h_X$ for the existing Ext left-homology data of the short complex
$S_X^n$ of $F_XI$, where $F_X=\operatorname{Hom}_C(X,-)$.

 The actual homology
map of the Coyoneda coefficient is the existing Ext source map conjugated by
the two native given-resolution homology charts.

Source: derived here. -/
theorem sourceHomologyMap_eq (g : X' ⟶ X) :
    HomologicalComplex.homologyMap
        (((sourceCoefficient g).mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex) n =
      (homologyDataExt X I n).homologyIso.hom ≫ sourceExtMap n g ≫
        (homologyDataExt X' I n).homologyIso.inv :=
  (sourceHomologyMapData I n g).homologyMap_eq

end CategoryTheory.DerivedCoyoneda
