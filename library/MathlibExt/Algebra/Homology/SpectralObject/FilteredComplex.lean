/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.SpectralObject.Basic
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.CokernelCompShortExact
public import Mathlib.CategoryTheory.ComposableArrows.One
public import Mathlib.Order.WithBotTop

/-!
# Interval quotients of monomorphic complex diagrams

For composable morphisms `f : A → B` and `g : B → D` in an abelian category, with `g`
monic, the cokernels form the short exact sequence
`cokernel f → cokernel (f ≫ g) → cokernel g`. Its maps and exactness come from
Mathlib's kernel/cokernel composition sequence. No monicity of `f` or projectivity is needed.
The sequence itself and the interval quotient functor need only zero morphisms and cokernels;
short exactness uses the abelian structure.

This quotient sequence supplies the interval short exact sequences of a monomorphic diagram
of cochain complexes. Their cohomology boundaries give the spectral-object connecting maps.
`FilteredComplexMappingCone` compares this quotient representation with Mathlib's canonical
mapping-cone spectral object precomposed with the diagram. The interval comparisons are
cone-to-cokernel quasi-isomorphisms and retain the native connecting-map sign.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

universe u v

namespace CategoryTheory.Abelian

section Cokernels

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCokernels C]

/-- For a commutative triangle `f ≫ g = h`, the quotient maps give
`cokernel f → cokernel h → cokernel g`. The middle object is the cokernel of the given
`h`, which need only equal `f ≫ g` propositionally. The interval quotient sequence uses
this transport for the image of a diagram composite. -/
def cokernelTriangleSequence {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (h : A ⟶ D)
    (w : f ≫ g = h) : ShortComplex C :=
  ShortComplex.mk
    (cokernel.map f h (𝟙 A) g (by simpa only [Category.id_comp] using w))
    (cokernel.map h g f (𝟙 D) (by simpa only [Category.comp_id] using w.symm)) (by
      apply (cancel_epi (cokernel.π f)).1
      simp only [Category.assoc, cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc,
        Category.id_comp, cokernel.condition, comp_zero])

end Cokernels

section ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A commutative triangle `f ≫ g = h` with `g` monic gives the short exact sequence
of the three cokernels. Neither `f` nor the specified composite is assumed monic. -/
theorem cokernelTriangleSequence_shortExact {A B D : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : A ⟶ D) (w : f ≫ g = h) [Mono g] :
    (cokernelTriangleSequence f g h w).ShortExact := by
  subst h
  exact CategoryTheory.cokernelCompShortComplex_shortExact f g

end ShortExact

end CategoryTheory.Abelian

namespace CategoryTheory.Abelian.SpectralObject

universe uI vI

section Cokernels

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCokernels C]
  {ι : Type uI} [Category.{vI} ι]

/-- A diagram in a category with zero morphisms and cokernels assigns to every interval
arrow its quotient object. A commuting square of interval arrows induces the canonical map
of cokernels. -/
def intervalQuotientFunctor (F : ι ⥤ C) : ComposableArrows ι 1 ⥤ C where
  obj S := cokernel (F.map S.hom)
  map {S T} φ := cokernel.map (F.map S.hom) (F.map T.hom)
    (F.map (ComposableArrows.app' φ 0)) (F.map (ComposableArrows.app' φ 1)) (by
      have h : S.hom ≫ ComposableArrows.app' φ 1 =
          ComposableArrows.app' φ 0 ≫ T.hom :=
        ComposableArrows.naturality' φ 0 1
      exact (F.map_comp _ _).symm.trans ((F.congr_map h).trans (F.map_comp _ _)))
  map_id S := by
    apply (cancel_epi (cokernel.π (F.map S.hom))).1
    simp only [ComposableArrows.app', NatTrans.id_app, cokernel.map,
      cokernel.π_desc, Category.comp_id]
    have hId : F.map (𝟙 (S.obj' 1)) = 𝟙 (F.obj (S.obj' 1)) := F.map_id (S.obj' 1)
    exact (congrArg (fun q => q ≫ cokernel.π (F.map S.hom)) hId).trans
      (Category.id_comp _)
  map_comp {S T U} φ ψ := by
    apply (cancel_epi (cokernel.π (F.map S.hom))).1
    simp only [ComposableArrows.app', NatTrans.comp_app,
      CategoryTheory.Functor.map_comp, Category.assoc,
      cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc]

/-- The quotient projection is natural with respect to a commuting square of interval arrows.
The map between upper endpoints is the component at `1`. -/
@[reassoc]
theorem intervalQuotientFunctor_π_map (F : ι ⥤ C)
    {S T : ComposableArrows ι 1} (φ : S ⟶ T) :
    cokernel.π (F.map S.hom) ≫ (intervalQuotientFunctor F).map φ =
      F.map (φ.app 1) ≫ cokernel.π (F.map T.hom) := by
  simp only [intervalQuotientFunctor, cokernel.map, cokernel.π_desc,
    ComposableArrows.app']
  rfl

/-- A diagram assigns a quotient short complex to every pair of composable interval arrows.
The three objects are the quotients of the first, composite and second arrow. -/
def intervalQuotientSequence (F : ι ⥤ C) (S : ComposableArrows ι 2) : ShortComplex C :=
  Abelian.cokernelTriangleSequence
    (F.map (S.map' 0 1)) (F.map (S.map' 1 2)) (F.map (S.map' 0 2))
    ((F.map_comp _ _).symm.trans (F.congr_map (S.map'_comp 0 1 2).symm))

end Cokernels

section ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type uI} [Category.{vI} ι]

/-- If all arrows of a diagram are mapped to monomorphisms, its interval quotient sequence
is short exact for every composable pair. -/
theorem intervalQuotientSequence_shortExact (F : ι ⥤ C)
    (hMono : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    (S : ComposableArrows ι 2) : (intervalQuotientSequence F S).ShortExact := by
  let instMonoSecondInterval : Mono (F.map (S.map' 1 2)) := hMono _
  exact Abelian.cokernelTriangleSequence_shortExact _ _ _ _

end ShortExact

section Cokernels

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCokernels C]
  {ι : Type uI} [Category.{vI} ι]

/-- A morphism of composable pairs gives the corresponding morphism between their quotient
sequences. The three components are canonical cokernel maps. -/
def intervalQuotientSequenceMap (F : ι ⥤ C)
    {S T : ComposableArrows ι 2} (φ : S ⟶ T) :
    intervalQuotientSequence F S ⟶ intervalQuotientSequence F T where
  τ₁ := (intervalQuotientFunctor F).map ((ComposableArrows.functorArrows ι 0 1 2).map φ)
  τ₂ := (intervalQuotientFunctor F).map ((ComposableArrows.functorArrows ι 0 2 2).map φ)
  τ₃ := (intervalQuotientFunctor F).map ((ComposableArrows.functorArrows ι 1 2 2).map φ)
  comm₁₂ := by
    apply (cancel_epi (cokernel.π (F.map (S.map' 0 1)))).1
    simp only [intervalQuotientFunctor, ComposableArrows.functorArrows,
      ComposableArrows.mk₁, ComposableArrows.Mk₁.map, ComposableArrows.hom,
      ComposableArrows.map', ComposableArrows.app', ComposableArrows.homMk₁,
      ComposableArrows.homMk, intervalQuotientSequence, Abelian.cokernelTriangleSequence,
      Category.assoc, cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc]
    have h : F.map (S.map' 1 2) ≫ F.map (ComposableArrows.app' φ 2) =
        F.map (ComposableArrows.app' φ 1) ≫ F.map (T.map' 1 2) :=
      (F.map_comp _ _).symm.trans
        ((F.congr_map (ComposableArrows.naturality' φ 1 2)).trans (F.map_comp _ _))
    simpa only [Category.assoc] using
      (congrArg
        (fun q : F.obj (S.obj' 1) ⟶ F.obj (T.obj' 2) =>
          q ≫ cokernel.π (F.map (T.map' 0 2))) h).symm
  comm₂₃ := by
    apply (cancel_epi (cokernel.π (F.map (S.map' 0 2)))).1
    simp only [intervalQuotientFunctor, ComposableArrows.functorArrows,
      ComposableArrows.mk₁, ComposableArrows.Mk₁.map, ComposableArrows.hom,
      ComposableArrows.map', ComposableArrows.app', ComposableArrows.homMk₁,
      ComposableArrows.homMk, intervalQuotientSequence, Abelian.cokernelTriangleSequence,
      Category.assoc, cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc, Category.id_comp]

/-- The first quotient-sequence map is induced by extending the upper interval endpoint. -/
theorem intervalQuotientSequence_f (F : ι ⥤ C) (S : ComposableArrows ι 2) :
    (intervalQuotientFunctor F).map
        ((ComposableArrows.mapFunctorArrows ι 0 1 0 2 2).app S) =
      (intervalQuotientSequence F S).f := by
  apply (cancel_epi (cokernel.π (F.map (S.map' 0 1)))).1
  simp only [intervalQuotientFunctor, intervalQuotientSequence,
    Abelian.cokernelTriangleSequence, ComposableArrows.functorArrows,
    ComposableArrows.mapFunctorArrows, ComposableArrows.mk₁, ComposableArrows.Mk₁.map,
    ComposableArrows.homMk₁, ComposableArrows.homMk, ComposableArrows.hom,
    ComposableArrows.map', ComposableArrows.app', cokernel.map, cokernel.π_desc]

/-- The second quotient-sequence map is induced by increasing the lower interval endpoint. -/
theorem intervalQuotientSequence_g (F : ι ⥤ C) (S : ComposableArrows ι 2) :
    (intervalQuotientFunctor F).map
        ((ComposableArrows.mapFunctorArrows ι 0 2 1 2 2).app S) =
      (intervalQuotientSequence F S).g := by
  apply (cancel_epi (cokernel.π (F.map (S.map' 0 2)))).1
  simp only [intervalQuotientFunctor, intervalQuotientSequence,
    Abelian.cokernelTriangleSequence, ComposableArrows.functorArrows,
    ComposableArrows.mapFunctorArrows, ComposableArrows.mk₁, ComposableArrows.Mk₁.map,
    ComposableArrows.homMk₁, ComposableArrows.homMk, ComposableArrows.hom,
    ComposableArrows.map', ComposableArrows.app', cokernel.map, cokernel.π_desc,
    Category.id_comp]
  change F.map (S.map' 2 2) ≫ cokernel.π (F.map (S.map' 1 2)) =
    cokernel.π (F.map (S.map' 1 2))
  rw [S.map'_self 2 (by decide), F.map_id (S.obj' 2), Category.id_comp]

end Cokernels

end CategoryTheory.Abelian.SpectralObject

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCoequalizers C]

/-- The relative cochain complex between two ordered integer cuts of an extended-integer
filtration is the cokernel of the corresponding filtration inclusion. -/
abbrev intervalComplex (F : EInt ⥤ CochainComplex C ℤ) (a b : ℤ) (hab : a ≤ b) :=
  cokernel (F.map (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab)))

/-- The canonical chain-map projection from the upper filtration piece to the relative complex. -/
def intervalComplexπ (F : EInt ⥤ CochainComplex C ℤ) (a b : ℤ) (hab : a ≤ b) :
    F.obj (b : EInt) ⟶ intervalComplex F a b hab :=
  cokernel.π _

/-- Evaluation of the relative-complex cokernel cofork in degree `n`. Its point is the
degree-`n` object of the relative complex, and its projection is the component of the
canonical chain-map quotient projection. -/
def intervalComponentCofork (F : EInt ⥤ CochainComplex C ℤ)
    (a b : ℤ) (hab : a ≤ b) (n : ℤ) :
    CokernelCofork
      ((F.map (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab))).f n) :=
  (CokernelCofork.ofπ (intervalComplexπ F a b hab) (cokernel.condition _)).map
    (HomologicalComplex.eval C (ComplexShape.up ℤ) n)

/-- The evaluated relative-complex cofork is a cokernel cofork because evaluation of complexes
preserves the finite colimit defining their cokernel. -/
def intervalComponentIsColimit (F : EInt ⥤ CochainComplex C ℤ)
    (a b : ℤ) (hab : a ≤ b) (n : ℤ) :
    IsColimit (intervalComponentCofork F a b hab n) :=
  CokernelCofork.mapIsColimit _ (cokernelIsCokernel _)
    (HomologicalComplex.eval C (ComplexShape.up ℤ) n)

end CategoryTheory.Abelian.SpectralObject

namespace CategoryTheory.Abelian.SpectralObject

universe uI vI

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type uI} [Category.{vI} ι]

/-- A monomorphic diagram of integer cochain complexes gives a spectral object whose interval
cohomology is the cohomology of the corresponding quotient complex. Its boundary maps are
the canonical homology boundaries of the short exact quotient sequences. -/
def ofMonicComplexDiagram (F : ι ⥤ CochainComplex C ℤ)
    (hMono : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f)) : SpectralObject C ι where
  H n := intervalQuotientFunctor F ⋙
    HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
  δ' n₀ n₁ h :=
    { app := fun S => (intervalQuotientSequence_shortExact F hMono S).δ n₀ n₁ h
      naturality := by
        intro S T φ
        change HomologicalComplex.homologyMap
            (intervalQuotientSequenceMap F φ).τ₃ n₀ ≫
              (intervalQuotientSequence_shortExact F hMono T).δ n₀ n₁ h =
          (intervalQuotientSequence_shortExact F hMono S).δ n₀ n₁ h ≫
            HomologicalComplex.homologyMap (intervalQuotientSequenceMap F φ).τ₁ n₁
        exact (HomologicalComplex.HomologySequence.δ_naturality
          (intervalQuotientSequenceMap F φ)
          (intervalQuotientSequence_shortExact F hMono S)
          (intervalQuotientSequence_shortExact F hMono T) n₀ n₁ h).symm }
  exact₁' n₀ n₁ h S := by
    change (ComposableArrows.mk₂
      ((intervalQuotientSequence_shortExact F hMono S).δ n₀ n₁ h)
      (HomologicalComplex.homologyMap ((intervalQuotientFunctor F).map
        ((ComposableArrows.mapFunctorArrows ι 0 1 0 2 2).app S)) n₁)).Exact
    rw [intervalQuotientSequence_f]
    have hExact := (intervalQuotientSequence_shortExact F hMono S).homology_exact₁ n₀ n₁ h
    exact hExact.exact_toComposableArrows
  exact₂' n S := by
    change (ComposableArrows.mk₂
      (HomologicalComplex.homologyMap ((intervalQuotientFunctor F).map
        ((ComposableArrows.mapFunctorArrows ι 0 1 0 2 2).app S)) n)
      (HomologicalComplex.homologyMap ((intervalQuotientFunctor F).map
        ((ComposableArrows.mapFunctorArrows ι 0 2 1 2 2).app S)) n)).Exact
    rw [intervalQuotientSequence_f, intervalQuotientSequence_g]
    have hExact := (intervalQuotientSequence_shortExact F hMono S).homology_exact₂ n
    exact hExact.exact_toComposableArrows
  exact₃' n₀ n₁ h S := by
    change (ComposableArrows.mk₂
      (HomologicalComplex.homologyMap ((intervalQuotientFunctor F).map
        ((ComposableArrows.mapFunctorArrows ι 0 2 1 2 2).app S)) n₀)
      ((intervalQuotientSequence_shortExact F hMono S).δ n₀ n₁ h)).Exact
    rw [intervalQuotientSequence_g]
    have hExact := (intervalQuotientSequence_shortExact F hMono S).homology_exact₃ n₀ n₁ h
    exact hExact.exact_toComposableArrows

/-- The connecting map of the quotient spectral representation is the native boundary
of its actual short exact interval quotient sequence. -/
theorem ofMonicComplexDiagram_δ (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    {i j k : ι} (f : i ⟶ j) (g : j ⟶ k) (n n' : ℤ) (hn : n + 1 = n') :
    (ofMonicComplexDiagram F hF).δ f g n n' hn =
      (intervalQuotientSequence_shortExact F hF (ComposableArrows.mk₂ f g)).δ n n' hn := rfl

end CategoryTheory.Abelian.SpectralObject
