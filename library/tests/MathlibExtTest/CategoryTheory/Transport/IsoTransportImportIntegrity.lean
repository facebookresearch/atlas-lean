/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Transport
public import MathlibExt.CategoryTheory.Transport.EqualityIsos
public import MathlibExt.CategoryTheory.Transport.EqualityIsoReceivers
public import MathlibExt.CategoryTheory.Transport.IsoWords
public import MathlibExt.CategoryTheory.Transport.IsoWordCancellation
public import MathlibExt.CategoryTheory.Transport.IsoWordEndpoints
public import MathlibExt.CategoryTheory.Transport.IsoWordOperations
public import MathlibExt.CategoryTheory.Transport.IsoWordRefinement
public import MathlibExt.CategoryTheory.Transport.MappedIsoWords
public import MathlibExt.CategoryTheory.Transport.TwoIsoPastings
public import MathlibExt.CategoryTheory.Iso
public import MathlibExt.CategoryTheory.Iso.CappedSquares
public import MathlibExt.CategoryTheory.Iso.ReceiverType
public import MathlibExt.CategoryTheory.Iso.ThreeComparisons
public import MathlibExt.CategoryTheory.EqToHom.MapEqualityTransport
public import MathlibExt.CategoryTheory.EqToHom.MapTransportChain
public import MathlibExt.CategoryTheory.Functor.FunctorEqualityTransport
public import MathlibExt.CategoryTheory.Functor.BifunctorTransport
public import MathlibExt.CategoryTheory.Functor.WholeMappingTransport
public import MathlibExt.CategoryTheory.Functor.HeterogeneousMaps
public import MathlibExt.CategoryTheory.Functor.WholePresheafTransport
public import MathlibExtTest.CategoryTheory.Transport.TwoIsoWords
public import MathlibExtTest.CategoryTheory.Iso.HEqProjectionTests
public import MathlibExtTest.CategoryTheory.Functor.FunctorEqualityTransportTests
public import MathlibExtTest.CategoryTheory.Functor.FunctorEqualityTransportLegacyTests
public import MathlibExtTest.CategoryTheory.Functor.BifunctorTransportTests
public import MathlibExtTest.CategoryTheory.Functor.WholeMappingTransportTests
public import MathlibExtTest.CategoryTheory.Functor.WholePresheafTransportTests

/-!
# Complete public imports of Iso words and categorical transport

All seven original test modules are imported whole. The examples combine
mapping, reversal, cancellation and refinement of complete chosen Iso words.
They also check the canonical inverse square, category receiver types,
conjugated naturality and whole transformation families.
-/

@[expose] public section

noncomputable section
open CategoryTheory

namespace MathlibExtTest.Transport.IsoTransportImportIntegrity

universe uC vC uD vD uR vR uI uP w

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

example {a b c : C} (F : C ⥤ D) (E : a ≅ b) (U : b ≅ c)
    {Rs Ss : List (IsoWordRegion C)}
    (hE : IsTransportedIsoWord E Rs) (hU : IsTransportedIsoWord U Ss) :
    IsTransportedIsoWord (F.mapIso (E ≪≫ U)).symm
      (((Rs ++ Ss).map (isoWordRegionMap F)).reverse.map isoWordRegionSymm) :=
  isTransportedIsoWord_symm (F.mapIso (E ≪≫ U))
    (isTransportedIsoWord_mapIso F (E ≪≫ U) (isTransportedIsoWord_trans E U hE hU))

example {a b x : C} (F : C ⥤ D) (R : a ≅ b) (E : x ≅ b)
    (before : List (IsoWordRegion C))
    (hE : IsTransportedIsoWord E (before ++ [isoWordRegionOf R])) :
    IsTransportedIsoWord (F.mapIso (E ≪≫ R.symm)) (before.map (isoWordRegionMap F)) :=
  isTransportedIsoWord_mapIso F (E ≪≫ R.symm)
    (isTransportedIsoWord_cancel_final R E before hE)

example {a b c d : C} (F : C ⥤ D) (E : a ≅ b) (U : c ≅ d)
    (before region after replacement : List (IsoWordRegion C)) (hne : region ≠ [])
    (hE : IsTransportedIsoWord E (before ++ region ++ after))
    (hOld : IsTransportedIsoWord U region) (hNew : IsTransportedIsoWord U replacement) :
    IsTransportedIsoWord (F.mapIso E)
      ((before ++ replacement ++ after).map (isoWordRegionMap F)) :=
  isTransportedIsoWord_mapIso F E
    (isTransportedIsoWord_refine_nonempty_at E U before region after replacement hne hE hOld hNew)

example {a₀ a₁ b₀ b₁ : C} (Top : a₀ ≅ a₁) (Bottom : b₀ ≅ b₁)
    (E₀ : a₀ ≅ b₀) (E₁ : a₁ ≅ b₁) (h : Top ≪≫ E₁ = E₀ ≪≫ Bottom) :
    E₀.symm ≪≫ Top = Bottom ≪≫ E₁.symm :=
  Iso.CappedSquares.reverse_square h.symm

example {R R' : Type uR} {cR : Category.{vR} R} {cR' : Category.{vR} R'}
    {X Y : R} {X' Y' : R'} (hR : R = R') (hCategory : HEq cR cR')
    (hX : HEq X X') (hY : HEq Y Y') :
    @Iso R cR X Y = @Iso R' cR' X' Y' :=
  isoType_eq_of_receiver_eq hR hCategory hX hY

example {A₁ A₂ B₁ B₂ H₁ H₂ K₁ K₂ : C}
    (e₁ : A₁ ≅ H₁) (e₂ : A₂ ≅ H₂) (t₁ : B₁ ≅ K₁) (t₂ : B₂ ≅ K₂)
    (d₁ : H₁ ⟶ K₁) (d₂ : H₂ ⟶ K₂) (f : A₂ ⟶ A₁) (g : B₂ ⟶ B₁)
    (a : H₂ ⟶ H₁) (b : K₂ ⟶ K₁)
    (hs : f ≫ e₁.hom = e₂.hom ≫ a) (ht : b ≫ t₁.inv = t₂.inv ≫ g)
    (hn : d₂ ≫ b = a ≫ d₁) :
    (e₂.hom ≫ d₂ ≫ t₂.inv) ≫ g = f ≫ (e₁.hom ≫ d₁ ≫ t₁.inv) :=
  Iso.conjugate_naturality e₁ e₂ t₁ t₂ d₁ d₂ f g a b hs ht hn

example {ι : Sort uI} (F : ι → C ⥤ D) {X Y : C} (f : X ⟶ Y)
    {n m : ι} (h : n = m) :
    (F n).map f ≫ eqToHom (congrArg (fun z => (F z).obj Y) h) =
      eqToHom (congrArg (fun z => (F z).obj X) h) ≫ (F m).map f :=
  CategoryTheory.eqToHom_naturality (fun i => (F i).map f) h

example {F F' G G' : C ⥤ Type w} (eF : F' = F) (eG : G' = G)
    {P : Type uP} (α : P → (F ⟶ G)) :
    HEq (fun p => Functor.WholePresheafTransport.transport eF eG (α p)) α :=
  Functor.WholePresheafTransport.transport_function_heq eF eG α

end MathlibExtTest.Transport.IsoTransportImportIntegrity
