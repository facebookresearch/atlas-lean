/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteRootTowers

/-!
# Restriction of finite denominator roots

Precompose the extended Deligne–Faltings structure and its arrows with the pulled-back
quotient power. Both orders of the power factorization matter: one identifies the
restriction to the base, and the other shows that reindexing preserves the trivial kernel.

Sources: Mattia Talpo and Angelo Vistoli, *Infinite root stacks and quasi-coherent sheaves
on logarithmic schemes*, https://arxiv.org/abs/1410.1164v2, §§3–4.
-/

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.DeligneFaltingsCategories
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves
open MathlibExt.AlgebraicGeometry.DenominatorRootFamilies
open MathlibExt.AlgebraicGeometry.DenominatorRootStacks
open MathlibExt.AlgebraicGeometry.FiniteRootTowers
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

public noncomputable section

namespace FiniteRootRestriction

-- Coherence diagrams differ only by transport of the indices of their module maps.
local macro "transport_diagram" : tactic => `(tactic|
  grind only [eqToHom_comp_heq, comp_eqToHom_heq, eqToHom_heq_id_dom,
    Category.id_comp, Category.comp_id])

private def chartAlong {Y : Scheme.{u}} {P Q : CommMonCat.{u}}
    (C : DeligneFaltingsChart Y Q) (s : P →* Q) (hs : ∀ a, s a = 1 → a = 1) :
    DeligneFaltingsChart Y P where
  module a := C.module (s a)
  line a := C.line (s a)
  sectionMap a := C.sectionMap (s a)
  unit := eqToIso (congrArg C.module s.map_one) ≪≫ C.unit
  multiplication a b := C.multiplication (s a) (s b) ≪≫
    eqToIso (congrArg C.module (s.map_mul a b).symm)
  unit_section := by
    have := C.unit_section
    have := s.map_one
    dsimp only [Iso.trans_hom, eqToIso.hom]
    transport_diagram
  multiplication_section a b := by
    have := C.multiplication_section (s a) (s b)
    have := s.map_mul a b
    dsimp only [Iso.trans_hom, eqToIso.hom]
    transport_diagram
  left_unit a := by
    have := C.left_unit (s a)
    have := s.map_one
    have := s.map_mul 1 a
    have := one_mul a
    have := one_mul (s a)
    dsimp only [Iso.trans_hom, eqToIso.hom]
    transport_diagram
  right_unit a := by
    have := C.right_unit (s a)
    have := s.map_one
    have := s.map_mul a 1
    have := mul_one a
    have := mul_one (s a)
    dsimp only [Iso.trans_hom, eqToIso.hom]
    transport_diagram
  symmetry a b := by
    have := C.symmetry (s a) (s b)
    have := s.map_mul a b
    have := s.map_mul b a
    have := mul_comm (s a) (s b)
    dsimp only [Iso.trans_hom, eqToIso.hom]
    transport_diagram
  associativity a b c := by
    have := C.associativity (s a) (s b) (s c)
    have := s.map_mul a b
    have := s.map_mul b c
    have := s.map_mul (a * b) c
    have := s.map_mul a (b * c)
    have := mul_assoc (s a) (s b) (s c)
    dsimp only [Iso.trans_hom, eqToIso.hom]
    transport_diagram
  trivial_kernel a ha := hs a (C.trivial_kernel (s a) ha)

private abbrev coeff {Y : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf Y}
    (k : A ⟶ A) (U : Y.Etale) := (k.hom.app (op U)).hom

private def structureAlong {Y : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf Y}
    (k : A ⟶ A) (E : Structure A)
    (hk : ∀ U a, coeff k U a = 1 → a = 1) : Structure A where
  chart U := chartAlong (E.chart U) (coeff k U) (hk U)
  tensorPullback := E.tensorPullback
  reindex {U V} f a := E.reindex f (coeff k U a) ≪≫
    eqToIso (congrArg (E.chart V).module (sheafMapNaturality k f a))
  reindex_section {U V} f a := by
    have := E.reindex_section f (coeff k U a)
    have := sheafMapNaturality k f a
    dsimp only [chartAlong, Iso.trans_hom, eqToIso.hom]
    transport_diagram
  reindex_unit {U V} f := by
    have := E.reindex_unit f
    have := (coeff k U).map_one
    have := (coeff k V).map_one
    have := (A.obj.map f.op).hom.map_one
    dsimp only [chartAlong, Iso.trans_hom, eqToIso.hom]
    transport_diagram
  reindex_multiplication {U V} f a b := by
    have := E.reindex_multiplication f (coeff k U a) (coeff k U b)
    have := (coeff k U).map_mul a b
    have := sheafMapNaturality k f a
    have := sheafMapNaturality k f b
    have := (coeff k V).map_mul (A.obj.map f.op a) (A.obj.map f.op b)
    have := (A.obj.map f.op).hom.map_mul (coeff k U a) (coeff k U b)
    have := (A.obj.map f.op).hom.map_mul a b
    dsimp only [chartAlong, Iso.trans_hom, eqToIso.hom]
    transport_diagram
  identity U a := by
    have := E.identity U (coeff k U a)
    have := ConcreteCategory.congr_hom (A.obj.map_id (op U)) a
    have := ConcreteCategory.congr_hom (A.obj.map_id (op U)) (coeff k U a)
    dsimp only [chartAlong, Iso.trans_hom, eqToIso.hom]
    transport_diagram
  composition {U V W} f g a := by
    have := E.composition f g (coeff k U a)
    have := sheafMapNaturality k f a
    have := sheafMapNaturality k g (A.obj.map f.op a)
    have := sheafMapNaturality k (g ≫ f) a
    have := mapComposition A f g (coeff k U a)
    dsimp only [chartAlong, Iso.trans_hom, eqToIso.hom]
    transport_diagram

private def coefficientComparison {Y : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf Y}
    (k : A ⟶ A) (E : Structure A)
    (hk : ∀ U a, coeff k U a = 1 → a = 1) : ComparisonAlong k (structureAlong k E hk) E where
  comparison _ _ := Iso.refl _
  section_eq _ _ := Category.comp_id _
  unit U := by simp [structureAlong, chartAlong]
  multiplication U a b := by simp [structureAlong, chartAlong]
  reindexing f a := by simp [structureAlong, chartAlong]

private theorem reflectsOne {Y : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf Y}
    {l : A ⟶ A} {D : Structure A} (E : Extension l D)
    (U : Y.Etale) (a : A.obj.obj (op U)) (ha : coeff l U a = 1) : a = 1 := by
  apply (D.chart U).trivial_kernel a
  refine ⟨E.restriction.comparison U a ≪≫ eqToIso (congrArg (E.extended.chart U).module ha) ≪≫
    (E.extended.chart U).unit, ?_⟩
  have := (E.extended.chart U).unit_section
  dsimp only [Iso.trans_hom, eqToIso.hom]
  rw [← Category.assoc, E.restriction.section_eq]
  transport_diagram

private theorem factorKernel {Y : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf Y}
    {j k l : A ⟶ A} (rev : k ≫ j = l) {D : Structure A}
    (E : Extension l D) (U : Y.Etale) (b : A.obj.obj (op U)) (hb : coeff k U b = 1) : b = 1 := by
  apply reflectsOne E U b
  cases rev
  change coeff j U (coeff k U b) = 1
  rw [hb, map_one]

private theorem factorIndex {Y : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf Y}
    {j k l : A ⟶ A} (e : j ≫ k = l)
    (U : Y.Etale) (a : A.obj.obj (op U)) : coeff l U a = coeff k U (coeff j U a) := by
  cases e
  rfl

private def restrictExtension {Y : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf Y}
    {j k l : A ⟶ A} (e : j ≫ k = l) (rev : k ≫ j = l)
    {D : Structure A} (E : Extension l D) : Extension j D where
  extended := structureAlong k E.extended (factorKernel rev E)
  restriction := {
    comparison := fun U a => E.restriction.comparison U a ≪≫
      eqToIso (congrArg (E.extended.chart U).module (factorIndex e U a))
    section_eq := by
      intro U a
      have := E.restriction.section_eq U a
      have := factorIndex e U a
      dsimp only [structureAlong, chartAlong, Iso.trans_hom, eqToIso.hom]
      transport_diagram
    unit := by
      intro U
      have := E.restriction.unit U
      have := (coeff j U).map_one
      have := (coeff k U).map_one
      have := (coeff l U).map_one
      dsimp only [structureAlong, chartAlong, Iso.trans_hom, eqToIso.hom]
      transport_diagram
    multiplication := by
      intro U a b
      have := E.restriction.multiplication U a b
      have := factorIndex e U a
      have := factorIndex e U b
      have := factorIndex e U (a * b)
      have := (coeff l U).map_mul a b
      have := (coeff j U).map_mul a b
      have := (coeff k U).map_mul (coeff j U a) (coeff j U b)
      dsimp only [structureAlong, chartAlong, Iso.trans_hom, eqToIso.hom]
      transport_diagram
    reindexing := by
      intro U V f a
      have := E.restriction.reindexing f a
      have := factorIndex e U a
      have := factorIndex e V (A.obj.map f.op a)
      have := sheafMapNaturality l f a
      have := sheafMapNaturality j f a
      have := sheafMapNaturality k f (coeff j U a)
      dsimp only [structureAlong, chartAlong, Iso.trans_hom, eqToIso.hom]
      transport_diagram }

private def restrictArrow {Y : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf Y}
    {j k l : A ⟶ A} (e : j ≫ k = l) (rev : k ≫ j = l)
    {D : Structure A} {E F : Extension l D} (f : E ⟶ F) :
    restrictExtension e rev E ⟶ restrictExtension e rev F where
  hom := {
    comparison := fun U a => f.hom.comparison U (coeff k U a)
    section_eq := fun U a => f.hom.section_eq U (coeff k U a)
    unit := by
      intro U
      have := f.hom.unit U
      have := (coeff k U).map_one
      dsimp only [restrictExtension, structureAlong, chartAlong, Iso.trans_hom, eqToIso.hom]
      transport_diagram
    multiplication := by
      intro U a b
      have := f.hom.multiplication U (coeff k U a) (coeff k U b)
      have := (coeff k U).map_mul a b
      dsimp only [restrictExtension, structureAlong, chartAlong, Iso.trans_hom, eqToIso.hom]
      transport_diagram
    reindexing := by
      intro U V g a
      have := f.hom.reindexing g (coeff k U a)
      have := sheafMapNaturality k g a
      dsimp only [restrictExtension, structureAlong, chartAlong, Iso.trans_hom, eqToIso.hom]
      transport_diagram }
  restriction U a := by
    cases e
    dsimp only [restrictExtension, structureAlong, chartAlong, Iso.trans_hom, eqToIso.hom]
    simp only [eqToHom_refl, Category.comp_id]
    exact f.restriction U a

private def restrictFunctor {Y : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf Y}
    {j k l : A ⟶ A} (e : j ≫ k = l) (rev : k ≫ j = l)
    (D : Structure A) : Extension l D ⥤ Extension j D where
  obj := restrictExtension e rev
  map := restrictArrow e rev
  map_id _ := Extension.Hom.ext (StructureHom.ext fun _ _ => rfl)
  map_comp _ _ := Extension.Hom.ext (StructureHom.ext fun _ _ => rfl)

end FiniteRootRestriction

open FiniteRootRestriction

/-- Restrict actual m-th roots to n-th roots by the literal exponent m/n. -/
def finiteRootRestriction
    [∀ (T Z : Scheme.{u}) (f : T ⟶ Z), HasInverseImage f]
    (I : NativeDFImages.{u}) (X : Scheme.{u})
    (A : DeligneFaltingsSheaves.MonoidSheaf X) (D : Structure A)
    (T : Over X) (n m : Exponent) (h : n.val ∣ m.val) : RootRestriction I D T n m h := by
  let e := pulledPower_comp (A := A) T n m h
  have rev : (monoidPullback T.hom).map (powerMap A (m.val / n.val)) ≫
      (monoidPullback T.hom).map (powerMap A n.val) =
        (monoidPullback T.hom).map (powerMap A m.val) := by
    rw [← Functor.map_comp, powerMap_comp, Nat.mul_comm, Nat.mul_div_cancel' h]
  exact {
    functor := (restrictFunctor e rev (pulledStructure I D T)).core
    comparison := fun E => coefficientComparison _ E.of.extended (factorKernel rev E.of)
    restriction := fun E V a => Category.comp_id _
    map_normalization := fun f V b => (Category.id_comp _).trans (Category.comp_id _).symm }
