/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import MathlibExt.Algebra.Homology.CartanEilenberg.HomProductLeftE1
public import MathlibExt.Algebra.Homology.CartanEilenberg.MixedResolutionTotalExtension

/-!
# Extending the signed E1 comparison to integer resolution degrees

The same native extension used in the mixed-resolution product total
commutes with taking coefficient homology. After taking the opposite and
applying the fixed coefficient-degree sign, an E1 quasi-isomorphism in
natural resolution degrees gives one in integer resolution degrees.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂ Opposite

universe u v

namespace HomologicalComplex₂

local notation "cN" => ComplexShape.down ℕ
local notation "cZ" => ComplexShape.down ℤ
local notation "downEmbedding" => ComplexShape.embeddingDownNatToInt

variable {D : Type u} [Category.{v} D] [Abelian D]

/-- Exactness of the resolution-axis zero extension, checked at each
integer resolution degree. -/
theorem resolutionAxisExtension_preservesHomology :
    ((downEmbedding).extendFunctor D).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  apply HomologicalComplex.exact_of_degreewise_exact
  intro p
  by_cases hp : ∃ n, (downEmbedding).f n = p
  · obtain ⟨n, hn⟩ := hp
    let e := (downEmbedding).extendFunctorCompEvalIso D hn
    change (S.map ((downEmbedding).extendFunctor D ⋙ HomologicalComplex.eval D cZ p)).Exact
    exact ShortComplex.exact_of_iso (S.mapNatIso e).symm (hS.map (HomologicalComplex.eval D cN n))
  · let T := (S.map ((downEmbedding).extendFunctor D)).map (HomologicalComplex.eval D cZ p)
    have hz : IsZero T.X₂ :=
      S.X₂.isZero_extend_X downEmbedding p (fun n hn => hp ⟨n, hn⟩)
    exact T.exact_of_isZero_X₂ hz

/-- Coefficient homology in the actual integer resolution rows. -/
abbrev integerResolutionHomologyFunctor (q : ℤ) :
    HomologicalComplex₂ D cZ cZ ⥤ ChainComplex D ℤ :=
  HomologicalComplex₂.flipFunctor D cZ cZ ⋙ (homologyFunctor D cZ q).mapHomologicalComplex cZ

/-- Coefficient homology in the original mixed rows. -/
abbrev naturalResolutionHomologyFunctor (q : ℤ) :
    HomologicalComplex₂ D cZ cN ⥤ ChainComplex D ℕ :=
  HomologicalComplex₂.flipFunctor D cZ cN ⋙ (homologyFunctor D cZ q).mapHomologicalComplex cN

/-- The integer row is the native zero extension of the original row.
The comparisons use the actual coefficient homology functors. -/
def extendResolutionHomologyNatIso (q : ℤ) :
    ((downEmbedding).extendFunctor D).mapHomologicalComplex cZ ⋙
      integerResolutionHomologyFunctor q ≅
      naturalResolutionHomologyFunctor q ⋙ (downEmbedding).extendFunctor D := by
  let E := (downEmbedding).extendFunctor D
  letI : E.PreservesHomology := resolutionAxisExtension_preservesHomology
  let eN : homologyFunctor (ChainComplex D ℕ) cZ q ≅ naturalResolutionHomologyFunctor q :=
    NatIso.ofComponents (fun L => resolutionHomologyRowIso L q)
      (fun f => resolutionHomologyRowIso_naturality f q)
  let eZ : homologyFunctor (ChainComplex D ℤ) cZ q ≅ integerResolutionHomologyFunctor q :=
    NatIso.ofComponents
      (fun L : HomologicalComplex₂ D cZ cZ =>
        flipHomologyEvaluationIso (HomologicalComplex₂.flip L) q) (fun {L M} f => by
      apply HomologicalComplex.hom_ext
      intro n
      let V := HomologicalComplex.eval D cZ n
      let g := (shortComplexFunctor (ChainComplex D ℤ) cZ q).map f
      change V.map (ShortComplex.homologyMap g) ≫ ((M.sc q).mapHomologyIso V).inv =
        ((L.sc q).mapHomologyIso V).inv ≫ ShortComplex.homologyMap (V.mapShortComplex.map g)
      exact ShortComplex.mapHomologyIso_inv_naturality g V)
  exact CategoryTheory.Functor.isoWhiskerLeft (E.mapHomologicalComplex cZ) eZ.symm ≪≫
    mapHomologyFunctorIso q E ≪≫ CategoryTheory.Functor.isoWhiskerRight eN E

/-- The canonical comparison to zero extension at the level of the actual
integer homology row. -/
abbrev extendResolutionHomologyRowIso (L : HomologicalComplex₂ D cZ cN) (q : ℤ) :
    (integerResolutionHomologyFunctor q).obj (extendResolutionAxis L) ≅
      (resolutionHomologyRow L q).extend downEmbedding :=
  (extendResolutionHomologyNatIso q).app L

theorem extendResolutionHomologyRowIso_naturality {L M : HomologicalComplex₂ D cZ cN}
    (f : L ⟶ M) (q : ℤ) :
    (integerResolutionHomologyFunctor q).map (extendResolutionAxisMap f) ≫
        (extendResolutionHomologyRowIso M q).hom =
      (extendResolutionHomologyRowIso L q).hom ≫
        extendMap (resolutionHomologyRowMap f q) downEmbedding :=
  (extendResolutionHomologyNatIso q).hom.naturality f

/-- The canonical retained object in an integer resolution degree. -/
def integerResolutionHomologyNatXIso
    (L : HomologicalComplex₂ D cZ cN) (q : ℤ) (n : ℕ) :
    ((integerResolutionHomologyFunctor q).obj (extendResolutionAxis L)).X (n : ℤ) ≅
      (resolutionHomologyRow L q).X n :=
  (HomologicalComplex.eval D cZ (n : ℤ)).mapIso (extendResolutionHomologyRowIso L q) ≪≫
    (resolutionHomologyRow L q).extendXIso downEmbedding
      (show (downEmbedding).f n = (n : ℤ) from rfl)

theorem integerResolutionHomologyNatXIso_naturality {L M : HomologicalComplex₂ D cZ cN}
    (f : L ⟶ M) (q : ℤ) (n : ℕ) :
    ((integerResolutionHomologyFunctor q).map (extendResolutionAxisMap f)).f (n : ℤ) ≫
        (integerResolutionHomologyNatXIso M q n).hom =
      (integerResolutionHomologyNatXIso L q n).hom ≫ (resolutionHomologyRowMap f q).f n := by
  let a := resolutionHomologyRowMap f q
  let b := (integerResolutionHomologyFunctor q).map (extendResolutionAxisMap f)
  let e := extendResolutionHomologyRowIso L q
  let e' := extendResolutionHomologyRowIso M q
  let hn : (downEmbedding).f n = (n : ℤ) := rfl
  let x := (resolutionHomologyRow L q).extendXIso downEmbedding hn
  let x' := (resolutionHomologyRow M q).extendXIso downEmbedding hn
  have h : b.f (n : ℤ) ≫ e'.hom.f (n : ℤ) =
      e.hom.f (n : ℤ) ≫ (extendMap a downEmbedding).f (n : ℤ) :=
    HomologicalComplex.congr_hom (extendResolutionHomologyRowIso_naturality f q) (n : ℤ)
  let U := ((resolutionHomologyRow L q).extend downEmbedding).X (n : ℤ)
  let W := ((resolutionHomologyRow M q).extend downEmbedding).X (n : ℤ)
  let Z := (resolutionHomologyRow M q).X n
  let extendedMap : U ⟶ W := (extendMap a downEmbedding).f (n : ℤ)
  have hread : extendedMap ≫ x'.hom = x.hom ≫ a.f n :=
    ((downEmbedding).extendFunctorCompEvalIso D hn).hom.naturality a
  change b.f (n : ℤ) ≫ (e'.hom.f (n : ℤ) ≫ x'.hom) =
    (e.hom.f (n : ℤ) ≫ x.hom) ≫ a.f n
  calc
    _ = (b.f (n : ℤ) ≫ e'.hom.f (n : ℤ)) ≫ x'.hom :=
      (Category.assoc (b.f (n : ℤ)) (e'.hom.f (n : ℤ)) x'.hom).symm
    _ = (e.hom.f (n : ℤ) ≫ extendedMap) ≫ x'.hom :=
      congrArg (fun z => z ≫ x'.hom) h
    _ = e.hom.f (n : ℤ) ≫ (extendedMap ≫ x'.hom) :=
      Category.assoc (e.hom.f (n : ℤ)) extendedMap x'.hom
    _ = e.hom.f (n : ℤ) ≫ (x.hom ≫ a.f n) :=
      congrArg (fun g : U ⟶ Z => e.hom.f (n : ℤ) ≫ g) hread
    _ = _ := (Category.assoc (e.hom.f (n : ℤ)) x.hom (a.f n)).symm

end HomologicalComplex₂

namespace CategoryTheory.ProjectiveResolution

local notation "cN" => ComplexShape.down ℕ
local notation "cZ" => ComplexShape.down ℤ
local notation "downEmbedding" => ComplexShape.embeddingDownNatToInt

private theorem quasiIso_signedUnopRowMap_iff {K L : ChainComplex (AddCommGrpCat.{v}ᵒᵖ) ℕ}
    (f : K ⟶ L) (q : ℤ) : QuasiIso (signedUnopRowMap f q) ↔ QuasiIso f := by
  let a := q.negOnePow
  let g : L.unop ⟶ K.unop := (HomologicalComplex.unopFunctor AddCommGrpCat.{v} cN).map f.op
  let e := integerUnitScaledNatCochainIso L.unop a
  let e' := integerUnitScaledNatCochainIso K.unop a
  have h : g ≫ e'.hom = e.hom ≫ signedUnopRowMap f q := by
    apply HomologicalComplex.hom_ext
    intro n
    change g.f n ≫ (a ^ n • 𝟙 (K.unop.X n)) =
      (a ^ n • 𝟙 (L.unop.X n)) ≫ g.f n
    rw [Linear.comp_units_smul, Linear.units_smul_comp, Category.comp_id, Category.id_comp]
  exact (quasiIso_iff_of_arrow_mk_iso g (signedUnopRowMap f q)
    (Arrow.isoMk' _ _ e e' h.symm)).symm.trans (quasiIso_unopFunctor_map_iff f)

/-- Applying the same unit to the two integer differentials keeps the components
of the given cochain map. -/
def scaleIntegerCoefficientRowMap {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℤ} (a : ℤˣ) (f : K ⟶ L) :
    K.integerUnitScaled a ⟶ L.integerUnitScaled a where
  f := f.f
  comm' i j _ := by
    change f.f i ≫ (a • L.d i j) = (a • K.d i j) ≫ f.f j
    rw [Linear.comp_units_smul, Linear.units_smul_comp, f.comm]

theorem scaleIntegerCoefficientRowMap_quasiIso {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℤ} (a : ℤˣ) (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (scaleIntegerCoefficientRowMap a f) := by
  let e := K.integerUnitScaledCochainIso a
  let e' := L.integerUnitScaledCochainIso a
  have h : f ≫ e'.hom = e.hom ≫ scaleIntegerCoefficientRowMap a f := by
    apply HomologicalComplex.hom_ext
    intro n
    change f.f n ≫ (a ^ n • 𝟙 (L.X n)) = (a ^ n • 𝟙 (K.X n)) ≫ f.f n
    rw [Linear.comp_units_smul, Linear.units_smul_comp, Category.comp_id, Category.id_comp]
  exact (quasiIso_iff_of_arrow_mk_iso f (scaleIntegerCoefficientRowMap a f)
    (Arrow.isoMk' _ _ e e' h.symm)).mp inferInstance

/-- The actual cochain E1 row on the integer-axis product presentation. -/
abbrev integerProductCoefficientE1Row
    (L : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cZ) (q : ℤ) :
    CochainComplex AddCommGrpCat.{v} ℤ :=
  ((integerResolutionHomologyFunctor q).obj L).unop.integerUnitScaled q.negOnePow

/-- The coefficient map on the actual signed integer-axis E1 rows. -/
def integerProductCoefficientE1Map {L M : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cZ}
    (f : L ⟶ M) (q : ℤ) :
    integerProductCoefficientE1Row M q ⟶ integerProductCoefficientE1Row L q :=
  scaleIntegerCoefficientRowMap q.negOnePow
    ((HomologicalComplex.unopFunctor AddCommGrpCat.{v} cZ).map
      ((integerResolutionHomologyFunctor q).map f).op)

/-- The signed E1 quasi-isomorphism on the original mixed product transports to the
actual integer-axis extension of the same bicomplex map. -/
theorem integerProductCoefficientE1Map_quasiIso_extendResolutionAxis
    {L M : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN} (f : L ⟶ M) (q : ℤ)
    [QuasiIso (productCoefficientE1Map f q)] :
    QuasiIso (integerProductCoefficientE1Map (extendResolutionAxisMap f) q) := by
  let a := resolutionHomologyRowMap f q
  have ha : QuasiIso a := (quasiIso_signedUnopRowMap_iff a q).1
    (show QuasiIso (productCoefficientE1Map f q) from inferInstance)
  have hExt : QuasiIso (extendMap a downEmbedding) :=
    (quasiIso_extendMap_iff a downEmbedding).2 ha
  let b := (integerResolutionHomologyFunctor q).map (extendResolutionAxisMap f)
  let e := extendResolutionHomologyRowIso L q
  let e' := extendResolutionHomologyRowIso M q
  have h : b ≫ e'.hom = e.hom ≫ extendMap a downEmbedding :=
    extendResolutionHomologyRowIso_naturality f q
  have hb : QuasiIso b := (quasiIso_iff_of_arrow_mk_iso b (extendMap a downEmbedding)
    (Arrow.isoMk' _ _ e e' h.symm)).2 hExt
  let bUnop := (HomologicalComplex.unopFunctor AddCommGrpCat.{v} cZ).map b.op
  have hbUnop : QuasiIso bUnop := (quasiIso_unopFunctor_map_iff b).2 hb
  exact @scaleIntegerCoefficientRowMap_quasiIso AddCommGrpCat.{v} _ _ _ _
    q.negOnePow bUnop hbUnop

theorem integerProductCoefficientE1Row_isZero_of_neg
    (L : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN)
    (q p : ℤ) (hp : p < 0) :
    IsZero ((integerProductCoefficientE1Row (extendResolutionAxis L) q).X p) := by
  let e := (HomologicalComplex.eval (AddCommGrpCat.{v}ᵒᵖ) cZ p).mapIso
    (extendResolutionHomologyRowIso L q)
  have hz : IsZero (((resolutionHomologyRow L q).extend downEmbedding).X p) :=
    (resolutionHomologyRow L q).isZero_extend_X downEmbedding p
      ((ComplexShape.notMem_range_embeddingDownNatToInt_iff p).2 hp)
  exact (hz.of_iso e).unop

theorem integerProductCoefficientE1Map_f_eq_zero_of_neg
    {L M : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN}
    (f : L ⟶ M) (q p : ℤ) (hp : p < 0) :
    (integerProductCoefficientE1Map (extendResolutionAxisMap f) q).f p = 0 :=
  (integerProductCoefficientE1Row_isZero_of_neg M q p hp).eq_of_src _ _

/-- The retained-object comparison for the signed cochain presentation. -/
def integerProductCoefficientE1NatXIso
    (L : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN) (q : ℤ) (n : ℕ) :
    (integerProductCoefficientE1Row (extendResolutionAxis L) q).X (n : ℤ) ≅
      ((resolutionHomologyRow L q).unop.integerUnitScaled q.negOnePow).X n :=
  (integerResolutionHomologyNatXIso L q n).symm.unop

/-- In retained resolution degrees the signed integer map is the original
signed E1 map through the canonical extension coordinates. -/
theorem integerProductCoefficientE1NatXIso_naturality
    {L M : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN} (f : L ⟶ M) (q : ℤ) (n : ℕ) :
    (integerProductCoefficientE1Map (extendResolutionAxisMap f) q).f (n : ℤ) ≫
        (integerProductCoefficientE1NatXIso L q n).hom =
      (integerProductCoefficientE1NatXIso M q n).hom ≫ (productCoefficientE1Map f q).f n := by
  let a := resolutionHomologyRowMap f q
  let b := (integerResolutionHomologyFunctor q).map (extendResolutionAxisMap f)
  let e := integerResolutionHomologyNatXIso L q n
  let e' := integerResolutionHomologyNatXIso M q n
  have h : b.f (n : ℤ) ≫ e'.hom = e.hom ≫ a.f n :=
    integerResolutionHomologyNatXIso_naturality f q n
  have hi : e.inv ≫ b.f (n : ℤ) = a.f n ≫ e'.inv :=
    (e.inv_comp_eq).2 (((e'.eq_comp_inv).2 h).trans (Category.assoc e.hom (a.f n) e'.inv))
  change (b.f (n : ℤ)).unop ≫ e.inv.unop = e'.inv.unop ≫ (a.f n).unop
  exact congrArg (fun g => g.unop) hi

end CategoryTheory.ProjectiveResolution
