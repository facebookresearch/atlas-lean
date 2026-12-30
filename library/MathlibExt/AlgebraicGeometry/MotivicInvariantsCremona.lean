/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.MotivicInvariantsDefs
public import MathlibExt.AlgebraicGeometry.Internal.MotivicQuinticResidue
public import MathlibExt.AlgebraicGeometry.Internal.MotivicCentreFields
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Algebra.CharZero.Infinite

/-!
# Cremona groups and pseudo-regularizable elements

A motivic cocycle assigns an element of an abelian group to each birational map of `𝕜`-varieties.
It takes composition of maps over `𝕜` to multiplication and is trivial on pseudo-isomorphisms from
a variety to itself. Its restriction to `Cr 𝕜 n` is a homomorphism trivial on pseudo-regularizable
elements. If the homomorphism is nontrivial, these elements cannot generate the group.

Theorem 1.2, parts (2) and (3), is formalized here. The first proof is due to H.-Y. Lin and
E. Shinder, *Motivic invariants of birational maps*, Ann. of Math. 199 (2024). Their paper was
read for this formalization, which makes no claim of independence or priority.
-/

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants

open CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable (𝕜 : Type) [Field 𝕜]

namespace Internal

/-- A cocycle on birational maps of `𝕜`-varieties, multiplicative for maps over `𝕜` and trivial on
pseudo-isomorphisms from a variety to itself. -/
private structure MotivicCocycle (G : Type*) [CommGroup G] where
  /-- The value of the cocycle on a birational map. -/
  toFun : ∀ {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y], X.BirationalMap Y → G
  /-- The cocycle turns composition of maps over `𝕜` into multiplication. -/
  map_trans : ∀ {X Y Z : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y] [Variety 𝕜 Z]
    (φ : X.BirationalMap Y) (ψ : Y.BirationalMap Z) [φ.IsOver (Spec (.of 𝕜))]
    [ψ.IsOver (Spec (.of 𝕜))], toFun (φ.trans ψ) = toFun φ * toFun ψ
  /-- The cocycle is trivial on pseudo-isomorphisms from a variety to itself. -/
  map_pseudoIso : ∀ {X : Scheme.{0}} [Variety 𝕜 X] (γ : X.PartialIso X), IsPseudoIso γ →
    toFun γ.toBirationalMap = 1

namespace MotivicCocycle

variable {𝕜} {G : Type*} [CommGroup G] (c : MotivicCocycle 𝕜 G)

private instance isOver_refl {X : Scheme.{0}} [Variety 𝕜 X] :
    (BirationalMap.refl X).IsOver (Spec (.of 𝕜)) :=
  (birationalAutOver X (Spec (.of 𝕜))).one_mem

private instance isOver_symm {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y] (φ : X.BirationalMap Y)
    [φ.IsOver (Spec (.of 𝕜))] : φ.symm.IsOver (Spec (.of 𝕜)) :=
  inferInstanceAs (φ.inv.IsOver (Y ↘ Spec (.of 𝕜)) (X ↘ Spec (.of 𝕜)))

private instance isOver_trans {X Y Z : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y] [Variety 𝕜 Z]
    (φ : X.BirationalMap Y) (ψ : Y.BirationalMap Z) [hφ : φ.IsOver (Spec (.of 𝕜))]
    [hψ : ψ.IsOver (Spec (.of 𝕜))] : (φ.trans ψ).IsOver (Spec (.of 𝕜)) :=
  RationalMap.isOver_comp φ.hom hφ ψ.hom hψ

/- A partial isomorphism over `𝕜` gives a birational map over `𝕜`. -/
private theorem isOver_toBirationalMap {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y]
    (γ : X.PartialIso Y) (hγ : γ.IsOver (X ↘ Spec (.of 𝕜)) (Y ↘ Spec (.of 𝕜))) :
    γ.toBirationalMap.IsOver (Spec (.of 𝕜)) := by
  have : γ.toPartialMap.IsOver (X ↘ Spec (.of 𝕜)) (Y ↘ Spec (.of 𝕜)) :=
    ⟨by
      change (γ.iso.hom ≫ γ.target.ι) ≫ _ = γ.source.ι ≫ _
      rw [Category.assoc]
      exact hγ⟩
  exact inferInstanceAs (γ.toRationalMap.IsOver (X ↘ Spec (.of 𝕜)) (Y ↘ Spec (.of 𝕜)))

/- A motivic cocycle is trivial on identity maps. -/
private theorem map_refl {X : Scheme.{0}} [Variety 𝕜 X] : c.toFun (BirationalMap.refl X) = 1 := by
  have h := c.map_trans (BirationalMap.refl X) (BirationalMap.refl X)
  rw [BirationalMap.refl_trans] at h
  simpa using h

/- A motivic cocycle sends the inverse of a birational map over `𝕜` to the inverse value. -/
private theorem map_symm {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y] (φ : X.BirationalMap Y)
    [φ.IsOver (Spec (.of 𝕜))] : c.toFun φ.symm = (c.toFun φ)⁻¹ := by
  have h := c.map_trans φ.symm φ
  rw [BirationalMap.symm_trans_self_id, c.map_refl] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/- A motivic cocycle restricted to the Cremona group `Cr 𝕜 n`, as a group homomorphism. -/
private noncomputable def crHom (n : ℕ) : Cr 𝕜 n →* G where
  toFun f := c.toFun f.1
  map_one' := c.map_refl
  map_mul' f g := c.map_trans f.1 g.1

/- A motivic cocycle is trivial on the pseudo-regularizable elements of `Cr 𝕜 n`. -/
private theorem crHom_eq_one_of_isPseudoRegularizable {n : ℕ} (f : Cr 𝕜 n)
    (hf : IsPseudoRegularizable 𝕜 f.1) : c.crHom n f = 1 := by
  obtain ⟨R⟩ := hf
  let := R.variety
  have := R.isOver_α
  have := isOver_toBirationalMap R.γ R.isOver_γ
  change c.toFun f.1 = 1
  rw [R.cond, c.map_trans, c.map_trans, c.map_pseudoIso _ R.isPseudoIso, c.map_symm, mul_one,
    mul_inv_cancel]

end MotivicCocycle

/- If a motivic cocycle is nontrivial on some element of `Cr 𝕜 n`, then `Cr 𝕜 n` is not
generated by its pseudo-regularizable elements. -/
private theorem not_genByPseudoRegularizable_of_motivicCocycle {n : ℕ} {G : Type*} [CommGroup G]
    (c : MotivicCocycle 𝕜 G) (f : Cr 𝕜 n) (hf : c.toFun f.1 ≠ 1) :
    ¬ GenByPseudoRegularizable 𝕜 n := by
  intro hgen
  have hle : Subgroup.closure {g : Cr 𝕜 n | IsPseudoRegularizable 𝕜 g.1} ≤ (c.crHom n).ker :=
    (Subgroup.closure_le _).2 fun g hg =>
      MonoidHom.mem_ker.2 (c.crHom_eq_one_of_isPseudoRegularizable g hg)
  rw [hgen] at hle
  exact hf (MonoidHom.mem_ker.1 (hle (Subgroup.mem_top f)))

/-! ### Divisorial valuations for the cocycle -/

section Divisorial

variable {X Y : Scheme.{0}}

/- The point to which a rational map from an irreducible scheme sends the generic point. -/
private noncomputable def genericImage [IrreducibleSpace X] (f : X ⤏ Y) : Y :=
  f.fromFunctionField (IsLocalRing.closedPoint X.functionField)

/- The ring map from the local ring at `genericImage f` to the function field of the source. -/
private noncomputable def stalkToFunctionField [IrreducibleSpace X] (f : X ⤏ Y) :
    Y.presheaf.stalk (genericImage f) ⟶ X.functionField :=
  Scheme.stalkClosedPointTo f.fromFunctionField

/- A valuation subring of the function field of an integral scheme `X` is divisorial on `X`
when it is the local ring of a codimension-one point of `X`. -/
private def IsDivisorialOn (X : Scheme.{0}) [IsIntegral X] (v : ValuationSubring X.functionField) :
    Prop :=
  ∃ x : X, Order.coheight x = 1 ∧
    v.toSubring = (algebraMap (X.presheaf.stalk x) X.functionField).range

/- A dominant rational map between irreducible schemes sends the generic point to the generic
point. -/
private theorem genericImage_eq_genericPoint [IrreducibleSpace X] [IrreducibleSpace Y] (f : X ⤏ Y)
    [f.IsDominant] : genericImage f = genericPoint Y := by
  set g := f.representative
  have hf : f = g.toRationalMap := f.toRationalMap_representative.symm
  have hx : genericPoint X ∈ g.domain :=
    (genericPoint_specializes _).mem_open g.domain.2 g.dense_domain.nonempty.choose_spec
  have : IrreducibleSpace g.domain := Subtype.irreducibleSpace
    ⟨⟨_, hx⟩, (IrreducibleSpace.isIrreducible_univ X).2.open_subset g.domain.2
      (Set.subset_univ _)⟩
  -- the closed point goes to the generic point of the domain
  have hp : g.domain.fromSpecStalkOfMem (genericPoint X) hx
      (IsLocalRing.closedPoint X.functionField) = genericPoint g.domain := by
    apply g.domain.ι.isOpenEmbedding.injective
    have h1 : g.domain.ι (g.domain.fromSpecStalkOfMem (genericPoint X) hx
        (IsLocalRing.closedPoint X.functionField)) = genericPoint X := by
      have h2 := congrArg (fun h => h (IsLocalRing.closedPoint X.functionField))
        (Scheme.Opens.fromSpecStalkOfMem_ι g.domain (genericPoint X) hx)
      simp only [Scheme.fromSpecStalk_closedPoint] at h2
      exact h2
    rw [h1, genericPoint_eq_of_isOpenImmersion]
  have hgen : IsGenericPoint (g.hom (genericPoint g.domain)) (Set.univ : Set Y) := by
    have h := (genericPoint_spec g.domain).image g.hom.continuous
    rwa [Set.image_univ, g.hom.denseRange.closure_range] at h
  have hval : genericImage f = g.hom (genericPoint g.domain) := by
    rw [genericImage, hf, RationalMap.fromFunctionField_toRationalMap]
    change g.hom (g.domain.fromSpecStalkOfMem (genericPoint X) hx
      (IsLocalRing.closedPoint X.functionField)) = _
    rw [hp]
  rw [hval]
  exact hgen.eq (genericPoint_spec Y)

/- The map of function fields induced by a dominant rational map. -/
private noncomputable def functionFieldMap [IrreducibleSpace X] [IrreducibleSpace Y] (f : X ⤏ Y)
    [f.IsDominant] : Y.functionField ⟶ X.functionField :=
  eqToHom (congrArg Y.presheaf.stalk (genericImage_eq_genericPoint f).symm) ≫
    stalkToFunctionField f

/- The divisorial valuations of `X` that a birational map `φ : X ⤏ Y` does not carry to
divisorial valuations of `Y`. -/
private def contracted [IsIntegral X] [IsIntegral Y] (φ : X.BirationalMap Y) :
    Set (ValuationSubring X.functionField) :=
  {v | IsDivisorialOn X v ∧ ¬ IsDivisorialOn Y (v.comap (functionFieldMap φ.hom).hom)}

/- The divisorial valuations of `Y` that a birational map `φ : X ⤏ Y` extracts: those that its
inverse contracts. -/
private def extracted [IsIntegral X] [IsIntegral Y] (φ : X.BirationalMap Y) :
    Set (ValuationSubring Y.functionField) :=
  contracted φ.symm

end Divisorial

/-! ### Pseudo-isomorphisms and divisorial valuations -/

section PseudoIso

variable {X Y : Scheme.{0}}

/- A point of coheight one lies in the source of a pseudo-isomorphism. -/
private theorem mem_source_of_coheight_eq_one {γ : X.PartialIso Y} (hγ : IsPseudoIso γ) {x : X}
    (hx : Order.coheight x = 1) : x ∈ γ.source := by
  by_contra h
  have h2 := hγ.codim_source x h
  rw [hx] at h2
  exact absurd h2 (by norm_num)

/- A point of coheight one lies in the target of a pseudo-isomorphism. -/
private theorem mem_target_of_coheight_eq_one {γ : X.PartialIso Y} (hγ : IsPseudoIso γ) {y : Y}
    (hy : Order.coheight y = 1) : y ∈ γ.target := by
  by_contra h
  have h2 := hγ.codim_target y h
  rw [hy] at h2
  exact absurd h2 (by norm_num)

/- Equal points give the specialization map between their stalks. -/
private theorem eqToHom_stalk {T : Scheme.{0}} {x y : T} (h : x = y) (hs : y ⤳ x) :
    eqToHom (congrArg T.presheaf.stalk h) = T.presheaf.stalkSpecializes hs := by
  subst h
  simp

/- The closed-point map of a morphism from the spectrum of a local ring through a stalk. -/
private theorem stalkClosedPointTo_SpecMap_fromSpecStalk {T : Scheme.{0}} {R : CommRingCat.{0}}
    [IsLocalRing R] {x : T} (ψ : T.presheaf.stalk x ⟶ R) [IsLocalHom ψ.hom]
    (hs : x ⤳ (Spec.map ψ ≫ T.fromSpecStalk x) (IsLocalRing.closedPoint R)) :
    stalkClosedPointTo (Spec.map ψ ≫ T.fromSpecStalk x) = T.presheaf.stalkSpecializes hs ≫ ψ := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU => ?_
  rw [germ_stalkClosedPointTo_Spec_fromSpecStalk, TopCat.Presheaf.germ_stalkSpecializes_assoc]

/- The local ring map induced by a partial isomorphism at a point of its source. -/
private noncomputable def stalkIsoOfMem (γ : X.PartialIso Y) (p : γ.source.toScheme) :
    Y.presheaf.stalk ((γ.iso.hom ≫ γ.target.ι) p) ⟶ X.presheaf.stalk (γ.source.ι p) :=
  (γ.iso.hom ≫ γ.target.ι).stalkMap p ≫ inv (γ.source.ι.stalkMap p)

/- The local ring map of a partial isomorphism is an isomorphism. -/
private instance isIso_stalkIsoOfMem (γ : X.PartialIso Y) (p : γ.source.toScheme) :
    IsIso (stalkIsoOfMem γ p) := by
  unfold stalkIsoOfMem
  infer_instance

/- The function-field map of a partial isomorphism, as a map of stalks. -/
private theorem stalkSpecializes_functionFieldMap [IsIntegral X] [IsIntegral Y]
    (γ : X.PartialIso Y) (p : γ.source.toScheme)
    (hy : genericPoint Y ⤳ (γ.iso.hom ≫ γ.target.ι) p) (hx : genericPoint X ⤳ γ.source.ι p) :
    Y.presheaf.stalkSpecializes hy ≫ functionFieldMap γ.toBirationalMap.hom =
      stalkIsoOfMem γ p ≫ X.presheaf.stalkSpecializes hx := by
  have hηs : genericPoint X ∈ γ.source :=
    (genericPoint_specializes _).mem_open γ.source.2 γ.dense_source.nonempty.choose_spec
  let pη : γ.source.toScheme := ⟨genericPoint X, hηs⟩
  let ψ := inv (γ.source.ι.stalkMap pη)
  let f := Spec.map ψ ≫ γ.source.toScheme.fromSpecStalk pη
  let hom := γ.iso.hom ≫ γ.target.ι
  have hcp : f (IsLocalRing.closedPoint X.functionField) = pη := by
    change γ.source.toScheme.fromSpecStalk pη (Spec.map ψ (IsLocalRing.closedPoint _)) = pη
    rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
  have hs : pη ⤳ f (IsLocalRing.closedPoint X.functionField) := by
    rw [hcp]
  have hs1 : genericImage γ.toBirationalMap.hom ⤳ genericPoint Y := by
    rw [genericImage_eq_genericPoint]
  change Y.presheaf.stalkSpecializes hy ≫ eqToHom (congrArg Y.presheaf.stalk
      (genericImage_eq_genericPoint γ.toBirationalMap.hom).symm) ≫ stalkClosedPointTo (f ≫ hom) = _
  rw [stalkClosedPointTo_comp, stalkClosedPointTo_SpecMap_fromSpecStalk ψ hs,
    eqToHom_stalk (genericImage_eq_genericPoint γ.toBirationalMap.hom).symm hs1]
  have h₃ : pη ⤳ p :=
    (γ.source.ι.isOpenEmbedding.isInducing.specializes_iff (x := pη) (y := p)).1 hx
  have h₂ : f (IsLocalRing.closedPoint X.functionField) ⤳ p := by
    rw [hcp]
    exact h₃
  have e1 : Y.presheaf.stalkSpecializes (hs1.trans hy) =
      Y.presheaf.stalkSpecializes (hom.base.hom.map_specializes h₂) := rfl
  have e2 : X.presheaf.stalkSpecializes hx =
      X.presheaf.stalkSpecializes (γ.source.ι.base.hom.map_specializes h₃) := rfl
  have nat2 := Scheme.Hom.stalkSpecializes_stalkMap γ.source.ι pη p h₃
  have key : inv (γ.source.ι.stalkMap p) ≫
      X.presheaf.stalkSpecializes (γ.source.ι.base.hom.map_specializes h₃) =
        γ.source.toScheme.presheaf.stalkSpecializes h₃ ≫ ψ := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← nat2, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have c1 := TopCat.Presheaf.stalkSpecializes_comp Y.presheaf hs1 hy
  erw [reassoc_of% c1]
  have nat1 := Scheme.Hom.stalkSpecializes_stalkMap hom
    (f (IsLocalRing.closedPoint X.functionField)) p h₂
  erw [reassoc_of% nat1]
  have c2 := TopCat.Presheaf.stalkSpecializes_comp γ.source.toScheme.presheaf hs h₂
  erw [reassoc_of% c2]
  rw [stalkIsoOfMem, Category.assoc]
  erw [key]
  rfl

/- The function-field map of a partial isomorphism is induced by its local rings. -/
private theorem functionFieldMap_algebraMap [IsIntegral X] [IsIntegral Y] (γ : X.PartialIso Y)
    (p : γ.source.toScheme) (a : Y.presheaf.stalk ((γ.iso.hom ≫ γ.target.ι) p)) :
    (functionFieldMap γ.toBirationalMap.hom).hom (algebraMap _ Y.functionField a) =
      algebraMap _ X.functionField ((stalkIsoOfMem γ p).hom a) := by
  have h := stalkSpecializes_functionFieldMap γ p ((genericPoint_spec Y).specializes trivial)
    ((genericPoint_spec X).specializes trivial)
  have h2 := congrArg (fun g => g.hom a) h
  simp only [CommRingCat.comp_apply] at h2
  exact h2

/- The function-field map of a partial isomorphism carries the local ring of a point of its
target onto the local ring of the corresponding point of its source. -/
private theorem comap_range_algebraMap [IsIntegral X] [IsIntegral Y] (γ : X.PartialIso Y)
    (p : γ.source.toScheme) :
    ((algebraMap (X.presheaf.stalk (γ.source.ι p)) X.functionField).range).comap
      (functionFieldMap γ.toBirationalMap.hom).hom =
    (algebraMap (Y.presheaf.stalk ((γ.iso.hom ≫ γ.target.ι) p)) Y.functionField).range := by
  ext t
  simp only [Subring.mem_comap, RingHom.mem_range]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨(inv (stalkIsoOfMem γ p)).hom b,
      (functionFieldMap γ.toBirationalMap.hom).hom.injective ?_⟩
    erw [functionFieldMap_algebraMap γ p]
    rw [← hb]
    congr 1
    rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]
  · rintro ⟨a, rfl⟩
    exact ⟨_, (functionFieldMap_algebraMap γ p a).symm⟩

/- A divisorial valuation centred in the source of a partial isomorphism stays divisorial. -/
private theorem isDivisorialOn_comap_of_mem_source [IsIntegral X] [IsIntegral Y]
    (γ : X.PartialIso Y) {v : ValuationSubring X.functionField} {x : X}
    (hx1 : Order.coheight x = 1)
    (hxv : v.toSubring = (algebraMap (X.presheaf.stalk x) X.functionField).range)
    (hx : x ∈ γ.source) :
    IsDivisorialOn Y (v.comap (functionFieldMap γ.toBirationalMap.hom).hom) := by
  set p : γ.source.toScheme := ⟨x, hx⟩
  refine ⟨(γ.iso.hom ≫ γ.target.ι) p, ?_, ?_⟩
  · rw [coheight_eq_of_isOpenImmersion, ← coheight_eq_of_isOpenImmersion γ.source.ι]
    exact hx1
  · exact (congrArg (fun S => S.comap (functionFieldMap γ.toBirationalMap.hom).hom) hxv).trans
      (comap_range_algebraMap γ p)

end PseudoIso

/-- A field extension of `𝕜`. -/
private structure FieldExt where
  /-- The field. -/
  carrier : Type
  [field : Field carrier]
  [algebra : Algebra 𝕜 carrier]

attribute [instance] FieldExt.field FieldExt.algebra

/- Isomorphism of field extensions of `𝕜`. -/
private instance FieldExt.setoid : Setoid (FieldExt 𝕜) where
  r K L := Nonempty (K.carrier ≃ₐ[𝕜] L.carrier)
  iseqv := ⟨fun _ => ⟨AlgEquiv.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

/- Birational types over `𝕜`: isomorphism classes of field extensions of `𝕜`. -/
private def BirType : Type 1 := Quotient (FieldExt.setoid 𝕜)

/- The ring map from `𝕜` to the function field of a `𝕜`-variety. -/
private noncomputable def toFunctionField (X : Scheme.{0}) [Variety 𝕜 X] : 𝕜 →+* X.functionField :=
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  ((Scheme.ΓSpecIso (CommRingCat.of 𝕜)).inv ≫ (X ↘ Spec (.of 𝕜)).appTop ≫
    X.germToFunctionField ⊤).hom

/- The birational type of the residue field of a local `𝕜`-algebra. -/
private noncomputable def resType (R : Type) [CommRing R] [IsLocalRing R] [Algebra 𝕜 R] :
    BirType 𝕜 :=
  ⟦⟨IsLocalRing.ResidueField R⟩⟧

/- Isomorphic local `𝕜`-algebras have the same residue type. -/
private theorem resType_eq_of_algEquiv {R S : Type} [CommRing R] [IsLocalRing R] [Algebra 𝕜 R]
    [CommRing S] [IsLocalRing S] [Algebra 𝕜 S] (e : R ≃ₐ[𝕜] S) :
    resType 𝕜 R = resType 𝕜 S :=
  Quotient.sound (show Nonempty (IsLocalRing.ResidueField R ≃ₐ[𝕜]
    IsLocalRing.ResidueField S) from ⟨IsLocalRing.ResidueField.mapAlgEquiv e⟩)

open Classical in
/- The birational type of a valuation subring `v` of the function field of a `𝕜`-variety: the
private class of its residue field when `v` contains `𝕜`, and the class of `𝕜` otherwise. -/
private noncomputable def valType {X : Scheme.{0}} [Variety 𝕜 X]
    (v : ValuationSubring X.functionField) :
    BirType 𝕜 :=
  if h : ∀ a : 𝕜, toFunctionField 𝕜 X a ∈ v then
    @resType 𝕜 _ v _ _ ((toFunctionField 𝕜 X).codRestrict v.toSubring h).toAlgebra
  else ⟦⟨𝕜⟩⟧

private theorem valType_of_mem {X : Scheme.{0}} [Variety 𝕜 X]
    (v : ValuationSubring X.functionField) (h : ∀ a : 𝕜, toFunctionField 𝕜 X a ∈ v) :
    valType 𝕜 v =
      @resType 𝕜 _ v _ _ ((toFunctionField 𝕜 X).codRestrict v.toSubring h).toAlgebra :=
  dite_eq_left h

private theorem valType_of_not_mem {X : Scheme.{0}} [Variety 𝕜 X]
    (v : ValuationSubring X.functionField) (h : ¬ ∀ a : 𝕜, toFunctionField 𝕜 X a ∈ v) :
    valType 𝕜 v = ⟦⟨𝕜⟩⟧ :=
  dite_eq_right h

/- The divisor class of a birational map: the extracted minus the contracted divisorial
valuations, by birational type, when both sets are finite (and `0` otherwise). -/
private noncomputable def divisorClass {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y]
    (φ : X.BirationalMap Y) : FreeAbelianGroup (BirType 𝕜) :=
  open Classical in
  if h : (extracted φ).Finite ∧ (contracted φ).Finite then
    ∑ w ∈ h.1.toFinset, FreeAbelianGroup.of (valType 𝕜 w) -
      ∑ v ∈ h.2.toFinset, FreeAbelianGroup.of (valType 𝕜 v)
  else 0

open Classical in
/- Telescoping of differences of sums over sets with finite differences. -/
private theorem sum_sdiff_telescope {α G : Type*} [AddCommGroup G] (c : α → G) {A B C : Set α}
    (h1 : (B \ A).Finite) (h2 : (A \ B).Finite) (h3 : (C \ B).Finite) (h4 : (B \ C).Finite)
    (h5 : (C \ A).Finite) (h6 : (A \ C).Finite) :
    ∑ x ∈ h5.toFinset, c x - ∑ x ∈ h6.toFinset, c x =
      (∑ x ∈ h1.toFinset, c x - ∑ x ∈ h2.toFinset, c x) +
        (∑ x ∈ h3.toFinset, c x - ∑ x ∈ h4.toFinset, c x) := by
  set S := h1.toFinset ∪ h2.toFinset ∪ h3.toFinset ∪ h4.toFinset ∪ h5.toFinset ∪ h6.toFinset
    with hS
  have key : ∀ (T : Set α) (hT : T.Finite), hT.toFinset ⊆ S →
      ∑ x ∈ hT.toFinset, c x = ∑ x ∈ S, if x ∈ T then c x else 0 := by
    intro T hT hsub
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
    exact ⟨fun hx => ⟨hsub (by simpa using hx), hx⟩, fun hx => hx.2⟩
  have s1 : h1.toFinset ⊆ S := fun x hx => by simp only [hS, Finset.mem_union]; tauto
  have s2 : h2.toFinset ⊆ S := fun x hx => by simp only [hS, Finset.mem_union]; tauto
  have s3 : h3.toFinset ⊆ S := fun x hx => by simp only [hS, Finset.mem_union]; tauto
  have s4 : h4.toFinset ⊆ S := fun x hx => by simp only [hS, Finset.mem_union]; tauto
  have s5 : h5.toFinset ⊆ S := fun x hx => by simp only [hS, Finset.mem_union]; tauto
  have s6 : h6.toFinset ⊆ S := fun x hx => by simp only [hS, Finset.mem_union]; tauto
  rw [key _ h1 s1, key _ h2 s2, key _ h3 s3, key _ h4 s4, key _ h5 s5, key _ h6 s6,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> by_cases hC : x ∈ C <;>
    simp [hA, hB, hC]

/- If two partial maps compose to the identity rational map, the composite is the inclusion on
some dense open. -/
private theorem exists_comp_eq_ι {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap X)
    (h : (f.comp g).toRationalMap = RationalMap.id X) :
    ∃ (W : X.Opens) (_ : Dense (W : Set X)) (hWl : W ≤ f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain),
      X.homOfLE hWl ≫ (f.domain.ι.isoImage (f.hom ⁻¹ᵁ g.domain)).inv ≫ f.hom ∣_ g.domain ≫
        g.hom = W.ι := by
  obtain ⟨W, hW, hWl, hWr, e⟩ := PartialMap.toRationalMap_eq_iff.mp h
  refine ⟨W, hW, hWl, ?_⟩
  have e' : X.homOfLE hWl ≫ (f.comp g).hom = X.homOfLE hWr ≫ (PartialMap.id X).hom := e
  rw [PartialMap.id_hom, Scheme.topIso_hom] at e'
  exact e'.trans (Scheme.homOfLE_ι X (le_top : W ≤ ⊤))

/- Where `g ∘ f` is the identity, `f` carries the points sent into `W'` to points that `g` sends
back into `W`. -/
private theorem range_subset_aux {X Y : Scheme.{0}} (f : X.PartialMap Y) (g : Y.PartialMap X)
    {W : X.Opens} {W' : Y.Opens} (hWf : W ≤ f.domain) (c : W.toScheme ⟶ g.domain)
    (hc1 : c ≫ g.domain.ι = X.homOfLE hWf ≫ f.hom) (hc2 : c ≫ g.hom = W.ι)
    (hUf : W ⊓ f.domain.ι ''ᵁ (f.hom ⁻¹ᵁ W') ≤ f.domain) :
    Set.range (X.homOfLE hUf ≫ f.hom) ⊆ Set.range (W' ⊓ g.domain.ι ''ᵁ (g.hom ⁻¹ᵁ W)).ι := by
  have hUW : W ⊓ f.domain.ι ''ᵁ (f.hom ⁻¹ᵁ W') ≤ W := inf_le_left
  have h1 : (X.homOfLE hUW ≫ c) ≫ g.domain.ι = X.homOfLE hUf ≫ f.hom := by
    rw [Category.assoc, hc1, Scheme.homOfLE_homOfLE_assoc]
  have h2 : (X.homOfLE hUW ≫ c) ≫ g.hom = (W ⊓ f.domain.ι ''ᵁ (f.hom ⁻¹ᵁ W')).ι := by
    rw [Category.assoc, hc2, Scheme.homOfLE_ι]
  have h3 : X.homOfLE hUf ≫ f.domain.ι = (W ⊓ f.domain.ι ''ᵁ (f.hom ⁻¹ᵁ W')).ι :=
    Scheme.homOfLE_ι _ _
  rintro _ ⟨u, rfl⟩
  rw [Scheme.Opens.range_ι]
  have p1 := congrArg (fun h => h u) h1
  have p2 := congrArg (fun h => h u) h2
  have p3 := congrArg (fun h => h u) h3
  simp only [Scheme.Hom.comp_apply] at p1 p2 p3
  rw [Scheme.Hom.comp_apply]
  refine ⟨?_, c (X.homOfLE hUW u), ?_, p1⟩
  · have hu : f.domain.ι (X.homOfLE hUf u) ∈ f.domain.ι ''ᵁ (f.hom ⁻¹ᵁ W') := by
      rw [p3]
      exact u.2.2
    exact (f.domain.ι.preimage_image_eq (f.hom ⁻¹ᵁ W')).le hu
  · change g.hom (c (X.homOfLE hUW u)) ∈ W
    rw [p2]
    exact u.2.1

/- Where `g ∘ f` is the identity, the two lifts compose to the identity. -/
private theorem lift_comp_lift_aux {X Y : Scheme.{0}} (f : X.PartialMap Y) (g : Y.PartialMap X)
    {W U : X.Opens} {V : Y.Opens} (hWf : W ≤ f.domain) (c : W.toScheme ⟶ g.domain)
    (hc1 : c ≫ g.domain.ι = X.homOfLE hWf ≫ f.hom) (hc2 : c ≫ g.hom = W.ι) (hUW : U ≤ W)
    (hVg : V ≤ g.domain) (a : U.toScheme ⟶ V) (b : V.toScheme ⟶ U)
    (ha : a ≫ V.ι = X.homOfLE (hUW.trans hWf) ≫ f.hom) (hb : b ≫ U.ι = Y.homOfLE hVg ≫ g.hom) :
    a ≫ b = 𝟙 _ := by
  rw [← cancel_mono U.ι, Category.assoc, hb, Category.id_comp]
  have h1 : a ≫ Y.homOfLE hVg = X.homOfLE hUW ≫ c := by
    rw [← cancel_mono g.domain.ι, Category.assoc, Scheme.homOfLE_ι, ha, Category.assoc, hc1,
      Scheme.homOfLE_homOfLE_assoc]
  rw [reassoc_of% h1, hc2, Scheme.homOfLE_ι]

/- Two dominant partial maps that are inverse to each other as rational maps restrict to an
isomorphism between dense opens. -/
private theorem exists_partialIso_of_comp {X Y : Scheme.{0}} [IrreducibleSpace X]
    [IrreducibleSpace Y] (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap X)
    [IsDominant g.hom] (hfg : (f.comp g).toRationalMap = RationalMap.id X)
    (hgf : (g.comp f).toRationalMap = RationalMap.id Y) :
    ∃ γ : X.PartialIso Y, γ.toPartialMap.toRationalMap = f.toRationalMap := by
  obtain ⟨W, hW, hWl, hW1⟩ := exists_comp_eq_ι f g hfg
  obtain ⟨W', hW', hW'l, hW'1⟩ := exists_comp_eq_ι g f hgf
  have hWf : W ≤ f.domain := hWl.trans (f.domain.ι_image_le _)
  have hW'g : W' ≤ g.domain := hW'l.trans (g.domain.ι_image_le _)
  let c : W.toScheme ⟶ g.domain :=
    X.homOfLE hWl ≫ (f.domain.ι.isoImage (f.hom ⁻¹ᵁ g.domain)).inv ≫ f.hom ∣_ g.domain
  have hc1 : c ≫ g.domain.ι = X.homOfLE hWf ≫ f.hom := by
    simp only [c, Category.assoc, morphismRestrict_ι, Scheme.Opens.isoImage_ι_inv_ι_assoc,
      Scheme.homOfLE_homOfLE_assoc]
  have hc2 : c ≫ g.hom = W.ι := by
    simpa only [c, Category.assoc] using hW1
  let c' : W'.toScheme ⟶ f.domain :=
    Y.homOfLE hW'l ≫ (g.domain.ι.isoImage (g.hom ⁻¹ᵁ f.domain)).inv ≫ g.hom ∣_ f.domain
  have hc1' : c' ≫ f.domain.ι = Y.homOfLE hW'g ≫ g.hom := by
    simp only [c', Category.assoc, morphismRestrict_ι, Scheme.Opens.isoImage_ι_inv_ι_assoc,
      Scheme.homOfLE_homOfLE_assoc]
  have hc2' : c' ≫ f.hom = W'.ι := by
    simpa only [c', Category.assoc] using hW'1
  let U : X.Opens := W ⊓ f.domain.ι ''ᵁ (f.hom ⁻¹ᵁ W')
  let V : Y.Opens := W' ⊓ g.domain.ι ''ᵁ (g.hom ⁻¹ᵁ W)
  have hUW : U ≤ W := inf_le_left
  have hVW' : V ≤ W' := inf_le_left
  have hUf : U ≤ f.domain := hUW.trans hWf
  have hVg : V ≤ g.domain := hVW'.trans hW'g
  let a : U.toScheme ⟶ V :=
    IsOpenImmersion.lift V.ι (X.homOfLE hUf ≫ f.hom) (range_subset_aux f g hWf c hc1 hc2 hUf)
  let b : V.toScheme ⟶ U :=
    IsOpenImmersion.lift U.ι (Y.homOfLE hVg ≫ g.hom) (range_subset_aux g f hW'g c' hc1' hc2' hVg)
  have hab : a ≫ b = 𝟙 _ := lift_comp_lift_aux f g hWf c hc1 hc2 hUW hVg a b
    (IsOpenImmersion.lift_fac _ _ _) (IsOpenImmersion.lift_fac _ _ _)
  have hba : b ≫ a = 𝟙 _ := lift_comp_lift_aux g f hW'g c' hc1' hc2' hVW' hUf b a
    (IsOpenImmersion.lift_fac _ _ _) (IsOpenImmersion.lift_fac _ _ _)
  have hUd : Dense (U : Set X) := by
    obtain ⟨q, hq⟩ := f.hom.denseRange.exists_mem_open W'.isOpen hW'.nonempty
    obtain ⟨x, hx⟩ := nonempty_preirreducible_inter W.isOpen
      (f.domain.ι ''ᵁ (f.hom ⁻¹ᵁ W')).isOpen hW.nonempty ⟨f.domain.ι q, q, hq, rfl⟩
    exact U.isOpen.dense ⟨x, hx⟩
  have hVd : Dense (V : Set Y) := by
    obtain ⟨q, hq⟩ := g.hom.denseRange.exists_mem_open W.isOpen hW.nonempty
    obtain ⟨x, hx⟩ := nonempty_preirreducible_inter W'.isOpen
      (g.domain.ι ''ᵁ (g.hom ⁻¹ᵁ W)).isOpen hW'.nonempty ⟨g.domain.ι q, q, hq, rfl⟩
    exact V.isOpen.dense ⟨x, hx⟩
  refine ⟨⟨U, hUd, V, hVd, ⟨a, b, hab, hba⟩⟩, ?_⟩
  rw [← PartialMap.restrict_toRationalMap f U hUd hUf]
  congr 1
  change (⟨U, hUd, a ≫ V.ι⟩ : X.PartialMap Y) = ⟨U, hUd, X.homOfLE hUf ≫ f.hom⟩
  congr 1
  exact IsOpenImmersion.lift_fac _ _ _

/- A birational map between `𝕜`-varieties is an isomorphism between dense open subschemes. -/
private theorem exists_partialIso_toBirationalMap {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y]
    (φ : X.BirationalMap Y) : ∃ γ : X.PartialIso Y, γ.toBirationalMap = φ := by
  have hfg : (φ.hom.representative.comp φ.inv.representative).toRationalMap =
      RationalMap.id X := by
    rw [← RationalMap.comp_def, φ.inv.toRationalMap_representative]
    exact φ.hom_comp_inv_id
  have hgf : (φ.inv.representative.comp φ.hom.representative).toRationalMap =
      RationalMap.id Y := by
    rw [← RationalMap.comp_def, φ.hom.toRationalMap_representative]
    exact φ.inv_comp_hom_id
  obtain ⟨γ, hγ⟩ := exists_partialIso_of_comp _ _ hfg hgf
  refine ⟨γ, BirationalMap.ext _ _ ?_⟩
  rw [PartialIso.toBirationalMap_hom]
  exact hγ.trans φ.hom.toRationalMap_representative

/- The underlying space of a `𝕜`-variety is Noetherian. -/
private theorem noetherianSpace_of_variety (X : Scheme.{0}) [Variety 𝕜 X] :
    TopologicalSpace.NoetherianSpace X := by
  have : LocallyOfFiniteType (X ↘ Spec (.of 𝕜)) := Variety.locallyOfFiniteType (𝕜 := 𝕜)
  have : QuasiCompact (X ↘ Spec (.of 𝕜)) := Variety.quasicompact (𝕜 := 𝕜)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of 𝕜))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of 𝕜))
  have : IsNoetherian X := {}
  infer_instance

/- A `𝕜`-variety has finitely many points of codimension one outside a nonempty open subset. -/
private theorem finite_coheight_eq_one_not_mem {X : Scheme.{0}} [Variety 𝕜 X] (U : X.Opens)
    (hU : (U : Set X).Nonempty) : {x : X | Order.coheight x = 1 ∧ x ∉ U}.Finite := by
  have := noetherianSpace_of_variety 𝕜 X
  obtain ⟨S, hSf, hSc, hSi, hSU⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible U.isOpen.isClosed_compl
  have hη : genericPoint X ∈ U := (genericPoint_specializes _).mem_open U.2 hU.choose_spec
  refine (hSf.biUnion fun t _ => Set.Subsingleton.finite (s := {x : X | IsGenericPoint x t})
    fun a ha b hb => IsGenericPoint.eq ha hb).subset ?_
  rintro x ⟨hx1, hxU⟩
  have hxS : x ∈ ⋃₀ S := by
    rw [← hSU]
    exact hxU
  obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.1 hxS
  have hgen := (hSi t ht).isGenericPoint_genericPoint (hSc t ht)
  set ξ := (hSi t ht).genericPoint
  have htU : t ⊆ (U : Set X)ᶜ := by
    rw [hSU]
    exact Set.subset_sUnion_of_mem ht
  have hξη : ξ < genericPoint X := show genericPoint X ⤳ ξ ∧ ¬ ξ ⤳ genericPoint X from
    ⟨genericPoint_specializes ξ, fun h => htU (h.mem_closed (hSc t ht) hgen.mem) hη⟩
  have hxeq : x = ξ := by
    by_contra hne
    have hxξ : x < ξ :=
      show ξ ⤳ x ∧ ¬ x ⤳ ξ from ⟨hgen.specializes hxt, fun h => hne (h.antisymm
        (hgen.specializes hxt)).eq⟩
    have h1 := Order.coheight_add_one_le hxξ
    have h2 := Order.coheight_add_one_le hξη
    rw [hx1] at h1
    have h3 : (1 : ℕ∞) ≤ Order.coheight ξ := le_trans le_add_self h2
    have h4 : (1 : ℕ∞) + 1 ≤ 1 := le_trans (add_le_add h3 (le_refl 1)) h1
    exact absurd h4 (by norm_num)
  exact Set.mem_biUnion ht (show IsGenericPoint x t from hxeq ▸ hgen)

/- A birational map over `𝕜` between `𝕜`-varieties contracts finitely many divisorial
valuations. -/
private theorem contracted_finite {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y]
    (φ : X.BirationalMap Y)
    [φ.IsOver (Spec (.of 𝕜))] : (contracted φ).Finite := by
  obtain ⟨γ, rfl⟩ := exists_partialIso_toBirationalMap 𝕜 φ
  have hS := finite_coheight_eq_one_not_mem 𝕜 γ.source γ.dense_source.nonempty
  let t : X → Set (ValuationSubring X.functionField) := fun x =>
    {v | v.toSubring = (algebraMap (X.presheaf.stalk x) X.functionField).range}
  have ht : ∀ x, (t x).Finite := fun x => Set.Subsingleton.finite fun v hv w hw =>
    ValuationSubring.toSubring_injective (hv.trans hw.symm)
  refine (hS.biUnion fun x _ => ht x).subset ?_
  rintro v ⟨⟨x, hx1, hxv⟩, hnot⟩
  by_cases hx : x ∈ γ.source
  · exact absurd (isDivisorialOn_comap_of_mem_source γ hx1 hxv hx) hnot
  · exact Set.mem_biUnion (show x ∈ {x : X | Order.coheight x = 1 ∧ x ∉ γ.source} from
      ⟨hx1, hx⟩) hxv

/- A local ring map out of a stalk is determined by the morphism of schemes it induces. -/
private theorem eq_of_specMap_fromSpecStalk {B : Scheme.{0}} {x : B} {R : CommRingCat.{0}}
    [IsLocalRing R] (u v : B.presheaf.stalk x ⟶ R) [IsLocalHom u.hom] [IsLocalHom v.hom]
    (h : Spec.map u ≫ B.fromSpecStalk x = Spec.map v ≫ B.fromSpecStalk x) : u = v := by
  have := (SpecToEquivOfLocalRing B R).symm.injective
    (a₁ := ⟨x, u, inferInstance⟩) (a₂ := ⟨x, v, inferInstance⟩) (by simpa using h)
  simp only [Sigma.mk.inj_iff, heq_eq_eq, Subtype.mk.injEq, true_and] at this
  exact this

/- Spectra of stalks at equal points. -/
private theorem specMap_eqToHom_fromSpecStalk {T : Scheme.{0}} {x y : T} (h : x = y) :
    Spec.map (eqToHom (congrArg T.presheaf.stalk h)) ≫ T.fromSpecStalk x = T.fromSpecStalk y := by
  subst h
  simp

/- A morphism from the spectrum of a local ring, recovered from its closed-point map. -/
private theorem specMap_eqToHom_stalkClosedPointTo {T : Scheme.{0}} {R : CommRingCat.{0}}
    [IsLocalRing R] {x : T} (G : Spec R ⟶ T) (h : x = G (IsLocalRing.closedPoint R)) :
    Spec.map (eqToHom (congrArg T.presheaf.stalk h) ≫ stalkClosedPointTo G) ≫ T.fromSpecStalk x =
      G := by
  rw [Spec.map_comp, Category.assoc, specMap_eqToHom_fromSpecStalk h]
  exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk G

/- The function-field map of a dominant rational map gives back its restriction to the generic
point. -/
private theorem specMap_functionFieldMap {A B : Scheme.{0}} [IrreducibleSpace A]
    [IrreducibleSpace B] (f : A ⤏ B) [f.IsDominant] :
    Spec.map (functionFieldMap f) ≫ B.fromSpecStalk (genericPoint B) = f.fromFunctionField :=
  specMap_eqToHom_stalkClosedPointTo f.fromFunctionField (genericImage_eq_genericPoint f).symm

/- The restriction of a composite rational map to the generic point. -/
private theorem fromFunctionField_comp {X Y Z : Scheme.{0}} [IrreducibleSpace X]
    [IrreducibleSpace Y] (f : X ⤏ Y) [f.IsDominant] (g : Y ⤏ Z) :
    (f.comp g).fromFunctionField = Spec.map (functionFieldMap f) ≫ g.fromFunctionField := by
  obtain ⟨g₀, rfl⟩ : ∃ g₀ : Y.PartialMap Z, g₀.toRationalMap = g :=
    ⟨g.representative, g.toRationalMap_representative⟩
  have hf' : f.fromFunctionField = f.representative.fromFunctionField := by
    rw [← RationalMap.fromFunctionField_toRationalMap, f.toRationalMap_representative]
  rw [RationalMap.comp_def, RationalMap.fromFunctionField_toRationalMap,
    RationalMap.fromFunctionField_toRationalMap]
  set f₀ := f.representative
  have hη : genericPoint X ∈ f₀.domain :=
    (genericPoint_specializes _).mem_open f₀.domain.2 f₀.dense_domain.nonempty.choose_spec
  have hηY : genericPoint Y ∈ g₀.domain :=
    (genericPoint_specializes _).mem_open g₀.domain.2 g₀.dense_domain.nonempty.choose_spec
  have hD : genericPoint X ∈ f₀.domain.ι ''ᵁ f₀.hom ⁻¹ᵁ g₀.domain :=
    (genericPoint_specializes _).mem_open (f₀.comp g₀).domain.2
      (f₀.comp g₀).dense_domain.nonempty.choose_spec
  have h2 : (f₀.domain.ι ''ᵁ f₀.hom ⁻¹ᵁ g₀.domain).fromSpecStalkOfMem (genericPoint X) hD ≫
      (f₀.domain.ι.isoImage (f₀.hom ⁻¹ᵁ g₀.domain)).inv ≫ (f₀.hom ⁻¹ᵁ g₀.domain).ι =
        f₀.domain.fromSpecStalkOfMem (genericPoint X) hη := by
    rw [← cancel_mono f₀.domain.ι, Category.assoc, Category.assoc, Scheme.Hom.isoImage_inv_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.Opens.fromSpecStalkOfMem_ι]
  have key : (f₀.domain.ι ''ᵁ f₀.hom ⁻¹ᵁ g₀.domain).fromSpecStalkOfMem (genericPoint X) hD ≫
      (f₀.domain.ι.isoImage (f₀.hom ⁻¹ᵁ g₀.domain)).inv ≫ f₀.hom ∣_ g₀.domain =
        Spec.map (functionFieldMap f) ≫ g₀.domain.fromSpecStalkOfMem (genericPoint Y) hηY := by
    rw [← cancel_mono g₀.domain.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, specMap_functionFieldMap f, hf',
      reassoc_of% h2]
    rfl
  exact (reassoc_of% key) g₀.hom

/- The function-field map of a composite is the composite of the function-field maps. -/
private theorem functionFieldMap_trans {X Y Z : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y]
    [Variety 𝕜 Z]
    (φ : X.BirationalMap Y) (ψ : Y.BirationalMap Z) :
    functionFieldMap (φ.trans ψ).hom = functionFieldMap ψ.hom ≫ functionFieldMap φ.hom := by
  refine eq_of_specMap_fromSpecStalk _ _ ?_
  rw [specMap_functionFieldMap, Spec.map_comp, Category.assoc, specMap_functionFieldMap]
  exact fromFunctionField_comp φ.hom ψ.hom

/- The function-field map of an identity birational map is the identity. -/
private theorem functionFieldMap_refl {X : Scheme.{0}} [Variety 𝕜 X] :
    functionFieldMap (BirationalMap.refl X).hom = 𝟙 _ := by
  have h := functionFieldMap_trans 𝕜 (BirationalMap.refl X) (BirationalMap.refl X)
  rw [BirationalMap.refl_trans] at h
  ext t
  have ht := congrArg (fun g => g.hom t) h
  simp only [CommRingCat.comp_apply] at ht
  simpa using (functionFieldMap (BirationalMap.refl X).hom).hom.injective ht.symm

/- A rational map over `S`, restricted to the generic point, is over `S`. -/
private theorem fromFunctionField_comp_of_isOver {X Y S : Scheme.{0}} [IsIntegral X] (f : X ⤏ Y)
    {sX : X ⟶ S} {sY : Y ⟶ S} (hf : f.IsOver sX sY) :
    f.fromFunctionField ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX := by
  have h := RationalMap.isOver_iff.mp hf
  obtain ⟨f, rfl⟩ := f.exists_rep
  simpa [RationalMap.fromFunctionField_toRationalMap] using! congr(RationalMap.fromFunctionField $h)

/- Germs at equal points. -/
private theorem germ_eqToHom {T : Scheme.{0}} (U : T.Opens) {x y : T} (h : x = y) (hx : x ∈ U) :
    T.presheaf.germ U x hx ≫ eqToHom (congrArg T.presheaf.stalk h) =
      T.presheaf.germ U y (h ▸ hx) := by
  subst h
  simp

/- The function-field map of a birational map over `𝕜` is a map of `𝕜`-algebras. -/
private theorem functionFieldMap_toFunctionField {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y]
    (φ : X.BirationalMap Y) [φ.IsOver (Spec (.of 𝕜))] (a : 𝕜) :
    (functionFieldMap φ.hom).hom (toFunctionField 𝕜 Y a) = toFunctionField 𝕜 X a := by
  have hO := fromFunctionField_comp_of_isOver φ.hom
    (inferInstance : φ.hom.IsOver (X ↘ Spec (.of 𝕜)) (Y ↘ Spec (.of 𝕜)))
  have key : (Y ↘ Spec (.of 𝕜)).appTop ≫ Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫
      functionFieldMap φ.hom =
      (X ↘ Spec (.of 𝕜)).appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial := by
    rw [functionFieldMap, stalkToFunctionField]
    erw [reassoc_of% (germ_eqToHom ⊤ (genericImage_eq_genericPoint φ.hom).symm trivial)]
    change (Y ↘ Spec (.of 𝕜)).appTop ≫ Y.presheaf.germ ⊤
      (φ.hom.fromFunctionField (IsLocalRing.closedPoint X.functionField)) trivial ≫
        stalkClosedPointTo φ.hom.fromFunctionField = _
    rw [Scheme.germ_stalkClosedPointTo φ.hom.fromFunctionField ⊤ trivial]
    change (φ.hom.fromFunctionField ≫ (Y ↘ Spec (.of 𝕜))).appTop ≫ _ = _
    rw [hO]
    change (X ↘ Spec (.of 𝕜)).appTop ≫ (X.fromSpecStalk (genericPoint X)).appTop ≫ _ = _
    rw [Scheme.fromSpecStalk_appTop]
    simp only [Category.assoc]
    conv_rhs => rw [← Category.comp_id (X.presheaf.germ ⊤ (genericPoint X) trivial)]
    congr 2
    rw [Iso.inv_comp_eq, Category.comp_id]
    conv_rhs => rw [← Category.id_comp (ΓSpecIso X.functionField).hom]
    congr 1
  have h2 := congrArg (fun g => g.hom ((Scheme.ΓSpecIso (CommRingCat.of 𝕜)).inv.hom a)) key
  simpa [toFunctionField, Scheme.germToFunctionField] using h2

/- The function-field map of a birational map is surjective. -/
private theorem functionFieldMap_surjective {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y]
    (φ : X.BirationalMap Y) : Function.Surjective (functionFieldMap φ.hom).hom := by
  intro t
  refine ⟨(functionFieldMap φ.symm.hom).hom t, ?_⟩
  have h := functionFieldMap_trans 𝕜 φ φ.symm
  have e : φ.trans φ.symm = BirationalMap.refl X := BirationalMap.symm_trans_self_id φ.symm
  rw [e, functionFieldMap_refl 𝕜] at h
  have ht := congrArg (fun g => g.hom t) h
  simp only [CommRingCat.comp_apply] at ht
  exact ht.symm

/- Pulling a valuation back along the function-field map of a birational map over `𝕜` keeps its
birational type. -/
private theorem valType_comap {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y] (φ : X.BirationalMap Y)
    [φ.IsOver (Spec (.of 𝕜))] (v : ValuationSubring X.functionField) :
    valType 𝕜 (v.comap (functionFieldMap φ.hom).hom) = valType 𝕜 v := by
  have hF := functionFieldMap_toFunctionField 𝕜 φ
  have hcond : (∀ a : 𝕜, toFunctionField 𝕜 Y a ∈ v.comap (functionFieldMap φ.hom).hom) ↔
      ∀ a : 𝕜, toFunctionField 𝕜 X a ∈ v := by
    simp only [ValuationSubring.mem_comap, hF]
  by_cases h2 : ∀ a : 𝕜, toFunctionField 𝕜 X a ∈ v
  · have h1 := hcond.2 h2
    rw [valType_of_mem 𝕜 _ h1, valType_of_mem 𝕜 _ h2]
    let algW : Algebra 𝕜 (v.comap (functionFieldMap φ.hom).hom) :=
      ((toFunctionField 𝕜 Y).codRestrict (v.comap (functionFieldMap φ.hom).hom).toSubring
        h1).toAlgebra
    let algV : Algebra 𝕜 v := ((toFunctionField 𝕜 X).codRestrict v.toSubring h2).toAlgebra
    let f : (v.comap (functionFieldMap φ.hom).hom) →+* v :=
      (functionFieldMap φ.hom).hom.restrict _ v fun x hx => hx
    have hf : Function.Bijective f := by
      refine ⟨fun x y hxy => Subtype.ext ((functionFieldMap φ.hom).hom.injective
        (congrArg Subtype.val hxy)), fun y => ?_⟩
      obtain ⟨t, ht⟩ := functionFieldMap_surjective 𝕜 φ y.1
      exact ⟨⟨t, show _ ∈ v from ht ▸ y.2⟩, Subtype.ext ht⟩
    exact resType_eq_of_algEquiv 𝕜
      (AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective f hf) fun a => Subtype.ext (hF a))
  · rw [valType_of_not_mem 𝕜 _ (fun h1 => h2 (hcond.1 h1)), valType_of_not_mem 𝕜 _ h2]

/- The map on valuation subrings induced by a birational map. -/
private noncomputable def vmap {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (φ : X.BirationalMap Y) (v : ValuationSubring X.functionField) :
    ValuationSubring Y.functionField :=
  v.comap (functionFieldMap φ.hom).hom

private theorem vmap_trans {X Y Z : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y] [Variety 𝕜 Z]
    (φ : X.BirationalMap Y) (ψ : Y.BirationalMap Z) (v : ValuationSubring X.functionField) :
    vmap (φ.trans ψ) v = vmap ψ (vmap φ v) := by
  simp only [vmap, functionFieldMap_trans 𝕜 φ ψ, ValuationSubring.comap_comap,
    CommRingCat.hom_comp]

private theorem vmap_refl {X : Scheme.{0}} [Variety 𝕜 X] (v : ValuationSubring X.functionField) :
    vmap (BirationalMap.refl X) v = v := by
  ext t
  rw [vmap, ValuationSubring.mem_comap, functionFieldMap_refl 𝕜]
  exact Iff.rfl

private theorem vmap_symm_vmap {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y]
    (φ : X.BirationalMap Y) (v : ValuationSubring X.functionField) :
    vmap φ.symm (vmap φ v) = v := by
  have e : φ.trans φ.symm = BirationalMap.refl X := BirationalMap.symm_trans_self_id φ.symm
  rw [← vmap_trans 𝕜, e, vmap_refl 𝕜]

/- The bijection of valuation subrings induced by a birational map. -/
private noncomputable def vequiv {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y]
    (φ : X.BirationalMap Y) :
    ValuationSubring X.functionField ≃ ValuationSubring Y.functionField where
  toFun := vmap φ
  invFun := vmap φ.symm
  left_inv := vmap_symm_vmap 𝕜 φ
  right_inv := vmap_symm_vmap 𝕜 φ.symm

private theorem valType_vequiv {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y]
    (φ : X.BirationalMap Y) [φ.IsOver (Spec (.of 𝕜))] (v : ValuationSubring X.functionField) :
    valType 𝕜 (vequiv 𝕜 φ v) = valType 𝕜 v :=
  valType_comap 𝕜 φ v

/- The divisor class is additive along composition of birational maps over `𝕜`. -/
private theorem divisorClass_trans {X Y Z : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y] [Variety 𝕜 Z]
    (φ : X.BirationalMap Y) (ψ : Y.BirationalMap Z) [φ.IsOver (Spec (.of 𝕜))]
    [ψ.IsOver (Spec (.of 𝕜))] :
    divisorClass 𝕜 (φ.trans ψ) = divisorClass 𝕜 φ + divisorClass 𝕜 ψ := by
  -- the divisorial valuations of `X`, `Y` and `Z`, all seen in `K(X)`
  let A : Set (ValuationSubring X.functionField) := {v | IsDivisorialOn X v}
  let B : Set (ValuationSubring X.functionField) := {v | IsDivisorialOn Y (vmap φ v)}
  let C : Set (ValuationSubring X.functionField) := {v | IsDivisorialOn Z (vmap (φ.trans ψ) v)}
  have mBA : ∀ v, v ∈ B \ A ↔ vequiv 𝕜 φ v ∈ extracted φ := fun v => by
    change (IsDivisorialOn Y (vmap φ v) ∧ ¬ IsDivisorialOn X v) ↔
      (IsDivisorialOn Y (vmap φ v) ∧ ¬ IsDivisorialOn X (vmap φ.symm (vmap φ v)))
    rw [vmap_symm_vmap 𝕜]
  have mBC : ∀ v, v ∈ B \ C ↔ vequiv 𝕜 φ v ∈ contracted ψ := fun v => by
    change (IsDivisorialOn Y (vmap φ v) ∧ ¬ IsDivisorialOn Z (vmap (φ.trans ψ) v)) ↔
      (IsDivisorialOn Y (vmap φ v) ∧ ¬ IsDivisorialOn Z (vmap ψ (vmap φ v)))
    rw [vmap_trans 𝕜]
  have mCB : ∀ v, v ∈ C \ B ↔ vequiv 𝕜 (φ.trans ψ) v ∈ extracted ψ := fun v => by
    change (IsDivisorialOn Z (vmap (φ.trans ψ) v) ∧ ¬ IsDivisorialOn Y (vmap φ v)) ↔
      (IsDivisorialOn Z (vmap (φ.trans ψ) v) ∧
        ¬ IsDivisorialOn Y (vmap ψ.symm (vmap (φ.trans ψ) v)))
    rw [vmap_trans 𝕜 φ ψ, vmap_symm_vmap 𝕜]
  have mCA : ∀ v, v ∈ C \ A ↔ vequiv 𝕜 (φ.trans ψ) v ∈ extracted (φ.trans ψ) := fun v => by
    change (IsDivisorialOn Z (vmap (φ.trans ψ) v) ∧ ¬ IsDivisorialOn X v) ↔
      (IsDivisorialOn Z (vmap (φ.trans ψ) v) ∧
        ¬ IsDivisorialOn X (vmap (φ.trans ψ).symm (vmap (φ.trans ψ) v)))
    rw [vmap_symm_vmap 𝕜]
  have fφ := contracted_finite 𝕜 φ
  have fφ' : (extracted φ).Finite := contracted_finite 𝕜 φ.symm
  have fψ := contracted_finite 𝕜 ψ
  have fψ' : (extracted ψ).Finite := contracted_finite 𝕜 ψ.symm
  have fχ := contracted_finite 𝕜 (φ.trans ψ)
  have fχ' : (extracted (φ.trans ψ)).Finite := contracted_finite 𝕜 (φ.trans ψ).symm
  have h1 : (B \ A).Finite :=
    (fφ'.preimage (vequiv 𝕜 φ).injective.injOn).subset fun v hv => (mBA v).1 hv
  have h2 : (A \ B).Finite := fφ
  have h3 : (C \ B).Finite :=
    (fψ'.preimage (vequiv 𝕜 (φ.trans ψ)).injective.injOn).subset fun v hv => (mCB v).1 hv
  have h4 : (B \ C).Finite :=
    (fψ.preimage (vequiv 𝕜 φ).injective.injOn).subset fun v hv => (mBC v).1 hv
  have h5 : (C \ A).Finite :=
    (fχ'.preimage (vequiv 𝕜 (φ.trans ψ)).injective.injOn).subset fun v hv => (mCA v).1 hv
  have h6 : (A \ C).Finite := fχ
  have hfφ : (extracted φ).Finite ∧ (contracted φ).Finite := ⟨fφ', fφ⟩
  have hfψ : (extracted ψ).Finite ∧ (contracted ψ).Finite := ⟨fψ', fψ⟩
  have hfχ : (extracted (φ.trans ψ)).Finite ∧ (contracted (φ.trans ψ)).Finite := ⟨fχ', fχ⟩
  have eφ : divisorClass 𝕜 φ = ∑ v ∈ h1.toFinset, FreeAbelianGroup.of (valType 𝕜 v) -
      ∑ v ∈ h2.toFinset, FreeAbelianGroup.of (valType 𝕜 v) := by
    rw [divisorClass, dite_eq_left_of_eq_true (eq_true hfφ)]
    refine congrArg₂ (· - ·) ?_ rfl
    exact (Finset.sum_equiv (vequiv 𝕜 φ) (fun v => by
        rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]; exact mBA v)
      fun v _ => by rw [valType_vequiv]).symm
  have eψ : divisorClass 𝕜 ψ = ∑ v ∈ h3.toFinset, FreeAbelianGroup.of (valType 𝕜 v) -
      ∑ v ∈ h4.toFinset, FreeAbelianGroup.of (valType 𝕜 v) := by
    rw [divisorClass, dite_eq_left_of_eq_true (eq_true hfψ)]
    refine congrArg₂ (· - ·) ?_ ?_
    · exact (Finset.sum_equiv (vequiv 𝕜 (φ.trans ψ)) (fun v => by
        rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]; exact mCB v)
        fun v _ => by rw [valType_vequiv]).symm
    · exact (Finset.sum_equiv (vequiv 𝕜 φ) (fun v => by
        rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]; exact mBC v)
        fun v _ => by rw [valType_vequiv]).symm
  have eχ : divisorClass 𝕜 (φ.trans ψ) = ∑ v ∈ h5.toFinset, FreeAbelianGroup.of (valType 𝕜 v) -
      ∑ v ∈ h6.toFinset, FreeAbelianGroup.of (valType 𝕜 v) := by
    rw [divisorClass, dite_eq_left_of_eq_true (eq_true hfχ)]
    refine congrArg₂ (· - ·) ?_ rfl
    exact (Finset.sum_equiv (vequiv 𝕜 (φ.trans ψ)) (fun v => by
        rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]; exact mCA v)
      fun v _ => by rw [valType_vequiv]).symm
  rw [eχ, eφ, eψ]
  exact sum_sdiff_telescope (fun v => FreeAbelianGroup.of (valType 𝕜 v)) h1 h2 h3 h4 h5 h6

/- A pseudo-isomorphism contracts no divisorial valuation. -/
private theorem contracted_pseudoIso {X : Scheme.{0}} [Variety 𝕜 X] (γ : X.PartialIso X)
    (hγ : IsPseudoIso γ) : contracted γ.toBirationalMap = ∅ := by
  ext v
  simp only [contracted, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  rintro ⟨x, hx1, hxv⟩
  exact isDivisorialOn_comap_of_mem_source γ hx1 hxv (mem_source_of_coheight_eq_one hγ hx1)

/- A pseudo-isomorphism extracts no divisorial valuation. -/
private theorem extracted_pseudoIso {X : Scheme.{0}} [Variety 𝕜 X] (γ : X.PartialIso X)
    (hγ : IsPseudoIso γ) : extracted γ.toBirationalMap = ∅ := by
  have hsymm : γ.toBirationalMap.symm = γ.symm.toBirationalMap := BirationalMap.ext _ _ rfl
  rw [extracted, hsymm]
  exact contracted_pseudoIso 𝕜 γ.symm ⟨hγ.codim_target, hγ.codim_source⟩

/- A pseudo-isomorphism has zero divisor class. -/
private theorem divisorClass_pseudoIso {X : Scheme.{0}} [Variety 𝕜 X] (γ : X.PartialIso X)
    (hγ : IsPseudoIso γ) : divisorClass 𝕜 γ.toBirationalMap = 0 := by
  have h1 := extracted_pseudoIso 𝕜 γ hγ
  have h2 := contracted_pseudoIso 𝕜 γ hγ
  have hfin : (extracted γ.toBirationalMap).Finite ∧ (contracted γ.toBirationalMap).Finite :=
    ⟨h1 ▸ Set.finite_empty, h2 ▸ Set.finite_empty⟩
  rw [divisorClass, dite_eq_left_of_eq_true (eq_true hfin)]
  have e1 : hfin.1.toFinset = ∅ := by simp [h1]
  have e2 : hfin.2.toFinset = ∅ := by simp [h2]
  rw [e1, e2, Finset.sum_empty, sub_zero]

/- **The divisorial motivic cocycle.** The divisor class of birational maps, as a motivic
cocycle. -/
private noncomputable def divisorCocycle :
    MotivicCocycle 𝕜 (Multiplicative (FreeAbelianGroup (BirType 𝕜)))
    where
  toFun φ := Multiplicative.ofAdd (divisorClass 𝕜 φ)
  map_trans φ ψ _ _ := by rw [divisorClass_trans, ofAdd_add]
  map_pseudoIso γ hγ := by rw [divisorClass_pseudoIso 𝕜 γ hγ, ofAdd_zero]

/- The divisor class of birational maps is a motivic cocycle. -/
private theorem exists_divisorCocycle :
    ∃ c : MotivicCocycle 𝕜 (Multiplicative (FreeAbelianGroup (BirType 𝕜))),
      ∀ {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y] (φ : X.BirationalMap Y),
        c.toFun φ = Multiplicative.ofAdd (divisorClass 𝕜 φ) :=
  ⟨divisorCocycle 𝕜, fun _ => rfl⟩

/-! ### Birational automorphisms from automorphisms of the function field -/

/- Global sections of the inclusion of a stalk. -/
private theorem fromSpecStalk_appTop_eq {T : Scheme.{0}} (x : T) :
    (T.fromSpecStalk x).appTop = T.presheaf.germ ⊤ x trivial ≫ (Scheme.ΓSpecIso _).inv := by
  rw [Scheme.fromSpecStalk_appTop]
  simp

/- Global sections of the spectrum of a ring map. -/
private theorem specMap_appTop {R S : CommRingCat.{0}} (f : R ⟶ S) :
    (Spec.map f).appTop = (Scheme.ΓSpecIso R).hom ≫ f ≫ (Scheme.ΓSpecIso S).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, Scheme.ΓSpecIso_naturality]

/- The generic point of a `𝕜`-variety followed by its structure map. -/
private theorem fromSpecStalk_comp_over {X : Scheme.{0}} [Variety 𝕜 X] :
    X.fromSpecStalk (genericPoint X) ≫ (X ↘ Spec (.of 𝕜)) =
      Spec.map (CommRingCat.ofHom (toFunctionField 𝕜 X)) := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, fromSpecStalk_appTop_eq, specMap_appTop]
  have e : CommRingCat.ofHom (toFunctionField 𝕜 X) = (Scheme.ΓSpecIso (CommRingCat.of 𝕜)).inv ≫
      (X ↘ Spec (.of 𝕜)).appTop ≫ X.germToFunctionField ⊤ := rfl
  rw [e]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rfl

/- A rational map sending the generic point to the generic point is dominant. -/
private theorem isDominant_of_fromFunctionField {X Y : Scheme.{0}} [IrreducibleSpace X]
    [IrreducibleSpace Y] (g : X ⤏ Y)
    (h : g.fromFunctionField (IsLocalRing.closedPoint X.functionField) = genericPoint Y) :
    g.IsDominant := by
  obtain ⟨p, rfl⟩ := g.exists_rep
  rw [PartialMap.isDominant_toRationalMap_iff]
  have hmem : genericPoint Y ∈ Set.range p.hom := by
    rw [← h]
    exact ⟨_, (Scheme.Hom.comp_apply (p.domain.fromSpecStalkOfMem _ _) p.hom _).symm⟩
  refine ⟨?_⟩
  rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro y
  exact closure_mono (Set.singleton_subset_iff.2 hmem)
    (specializes_iff_mem_closure.1 (genericPoint_specializes y))

/- The rational map of a `𝕜`-variety induced by an endomorphism of its function field over `𝕜`. -/
private noncomputable def ratMapOf {X : Scheme.{0}} [Variety 𝕜 X]
    (τ : X.functionField ⟶ X.functionField)
    (hτ : CommRingCat.ofHom (toFunctionField 𝕜 X) ≫ τ = CommRingCat.ofHom (toFunctionField 𝕜 X)) :
    X ⤏ X :=
  haveI : LocallyOfFiniteType (X ↘ Spec (.of 𝕜)) := Variety.locallyOfFiniteType (𝕜 := 𝕜)
  RationalMap.ofFunctionField (X ↘ Spec (.of 𝕜)) (X ↘ Spec (.of 𝕜))
    (Spec.map τ ≫ X.fromSpecStalk (genericPoint X))
    (by rw [Category.assoc, fromSpecStalk_comp_over, ← Spec.map_comp, hτ])

private theorem fromFunctionField_ratMapOf {X : Scheme.{0}} [Variety 𝕜 X]
    (τ : X.functionField ⟶ X.functionField)
    (hτ : CommRingCat.ofHom (toFunctionField 𝕜 X) ≫ τ = CommRingCat.ofHom (toFunctionField 𝕜 X)) :
    (ratMapOf 𝕜 τ hτ).fromFunctionField = Spec.map τ ≫ X.fromSpecStalk (genericPoint X) := by
  have : LocallyOfFiniteType (X ↘ Spec (.of 𝕜)) := Variety.locallyOfFiniteType (𝕜 := 𝕜)
  exact RationalMap.fromFunctionField_ofFunctionField _ _ _ _

private instance isDominant_ratMapOf {X : Scheme.{0}} [Variety 𝕜 X]
    (τ : X.functionField ⟶ X.functionField)
    (hτ : CommRingCat.ofHom (toFunctionField 𝕜 X) ≫ τ = CommRingCat.ofHom (toFunctionField 𝕜 X)) :
    (ratMapOf 𝕜 τ hτ).IsDominant := by
  apply isDominant_of_fromFunctionField
  rw [fromFunctionField_ratMapOf]
  exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg (X.fromSpecStalk (genericPoint X))
    (Spec_closedPoint (f := τ))).trans Scheme.fromSpecStalk_closedPoint)

private theorem functionFieldMap_ratMapOf {X : Scheme.{0}} [Variety 𝕜 X]
    (τ : X.functionField ⟶ X.functionField)
    (hτ : CommRingCat.ofHom (toFunctionField 𝕜 X) ≫ τ = CommRingCat.ofHom (toFunctionField 𝕜 X)) :
    functionFieldMap (ratMapOf 𝕜 τ hτ) = τ := by
  refine eq_of_specMap_fromSpecStalk _ _ ?_
  rw [specMap_functionFieldMap, fromFunctionField_ratMapOf]

private theorem isOver_ratMapOf {X : Scheme.{0}} [Variety 𝕜 X]
    (τ : X.functionField ⟶ X.functionField)
    (hτ : CommRingCat.ofHom (toFunctionField 𝕜 X) ≫ τ = CommRingCat.ofHom (toFunctionField 𝕜 X)) :
    (ratMapOf 𝕜 τ hτ).IsOver (X ↘ Spec (.of 𝕜)) (X ↘ Spec (.of 𝕜)) := by
  have : LocallyOfFiniteType (X ↘ Spec (.of 𝕜)) := Variety.locallyOfFiniteType (𝕜 := 𝕜)
  exact RationalMap.isOver_iff.mpr (RationalMap.equivFunctionField (X ↘ Spec (.of 𝕜))
    (X ↘ Spec (.of 𝕜)) ⟨Spec.map τ ≫ X.fromSpecStalk (genericPoint X),
      by rw [Category.assoc, fromSpecStalk_comp_over, ← Spec.map_comp, hτ]⟩).2

private theorem ratMapOf_comp {X : Scheme.{0}} [Variety 𝕜 X]
    (τ ρ : X.functionField ⟶ X.functionField)
    (hτ : CommRingCat.ofHom (toFunctionField 𝕜 X) ≫ τ = CommRingCat.ofHom (toFunctionField 𝕜 X))
    (hρ : CommRingCat.ofHom (toFunctionField 𝕜 X) ≫ ρ = CommRingCat.ofHom (toFunctionField 𝕜 X))
    (h : ρ ≫ τ = 𝟙 _) :
    (ratMapOf 𝕜 τ hτ).comp (ratMapOf 𝕜 ρ hρ) = RationalMap.id X := by
  apply RationalMap.eq_of_fromFunctionField_eq
  rw [fromFunctionField_comp, functionFieldMap_ratMapOf, fromFunctionField_ratMapOf,
    ← Category.assoc, ← Spec.map_comp, h, Spec.map_id, Category.id_comp]
  exact ((PartialMap.fromSpecStalkOfMem_toPartialMap (𝟙 X) (genericPoint X)).trans
    (Category.comp_id _)).symm

private theorem toFunctionField_comp_inv {X : Scheme.{0}} [Variety 𝕜 X]
    (σ : X.functionField ≅ X.functionField)
    (hσ : CommRingCat.ofHom (toFunctionField 𝕜 X) ≫ σ.hom =
      CommRingCat.ofHom (toFunctionField 𝕜 X)) :
    CommRingCat.ofHom (toFunctionField 𝕜 X) ≫ σ.inv = CommRingCat.ofHom (toFunctionField 𝕜 X) := by
  rw [Iso.comp_inv_eq]
  exact hσ.symm

/- The birational automorphism induced by an automorphism of the function field over `𝕜`. -/
private noncomputable def birOfIso {X : Scheme.{0}} [Variety 𝕜 X]
    (σ : X.functionField ≅ X.functionField)
    (hσ : CommRingCat.ofHom (toFunctionField 𝕜 X) ≫ σ.hom =
      CommRingCat.ofHom (toFunctionField 𝕜 X)) :
    X.BirationalMap X where
  hom := ratMapOf 𝕜 σ.hom hσ
  inv := ratMapOf 𝕜 σ.inv (toFunctionField_comp_inv 𝕜 σ hσ)
  hom_comp_inv_id := ratMapOf_comp 𝕜 σ.hom σ.inv hσ (toFunctionField_comp_inv 𝕜 σ hσ)
    σ.inv_hom_id
  inv_comp_hom_id := ratMapOf_comp 𝕜 σ.inv σ.hom (toFunctionField_comp_inv 𝕜 σ hσ) hσ
    σ.hom_inv_id

/- Every automorphism over `𝕜` of the function field of a `𝕜`-variety is the function-field map
of a birational automorphism over `𝕜`. -/
private theorem exists_birationalAutOver {X : Scheme.{0}} [Variety 𝕜 X]
    (σ : X.functionField ≅ X.functionField)
    (hσ : CommRingCat.ofHom (toFunctionField 𝕜 X) ≫ σ.hom =
      CommRingCat.ofHom (toFunctionField 𝕜 X)) :
    ∃ f : X.birationalAutOver (Spec (.of 𝕜)), functionFieldMap f.1.hom = σ.hom :=
  ⟨⟨birOfIso 𝕜 σ hσ, isOver_ratMapOf 𝕜 σ.hom hσ⟩, functionFieldMap_ratMapOf 𝕜 σ.hom hσ⟩

/- A birational map over `𝕜` has nonzero divisor class when the birational type of one of its
contracted divisorial valuations is the type of no extracted one. -/
private theorem divisorClass_ne_zero_of_contracted {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y]
    (φ : X.BirationalMap Y) [φ.IsOver (Spec (.of 𝕜))] {v : ValuationSubring X.functionField}
    (hv : v ∈ contracted φ) (hw : ∀ w ∈ extracted φ, valType 𝕜 w ≠ valType 𝕜 v) :
    divisorClass 𝕜 φ ≠ 0 := by
  classical
  have hfin : (extracted φ).Finite ∧ (contracted φ).Finite :=
    ⟨contracted_finite 𝕜 φ.symm, contracted_finite 𝕜 φ⟩
  rw [divisorClass, dite_eq_left_of_eq_true (eq_true hfin)]
  intro h
  let e : FreeAbelianGroup (BirType 𝕜) →+ ℤ :=
    FreeAbelianGroup.lift fun t => if t = valType 𝕜 v then 1 else 0
  have he := congrArg e h
  rw [map_sub, map_sum, map_sum, map_zero] at he
  simp only [e, FreeAbelianGroup.lift_apply_of] at he
  have h1 : ∑ w ∈ hfin.1.toFinset, (if valType 𝕜 w = valType 𝕜 v then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun w hw' => ite_eq_right (hw w (hfin.1.mem_toFinset.1 hw'))
  have h2 : 1 ≤ ∑ v' ∈ hfin.2.toFinset, (if valType 𝕜 v' = valType 𝕜 v then (1 : ℤ) else 0) :=
    calc (1 : ℤ) = if valType 𝕜 v = valType 𝕜 v then 1 else 0 := by simp
      _ ≤ _ := Finset.single_le_sum
        (f := fun v' => if valType 𝕜 v' = valType 𝕜 v then (1 : ℤ) else 0)
        (fun i _ => by split_ifs <;> norm_num) (hfin.2.mem_toFinset.2 hv)
  rw [h1] at he
  linarith

/- The identity birational map has zero divisor class. -/
private theorem divisorClass_refl {X : Scheme.{0}} [Variety 𝕜 X] :
    divisorClass 𝕜 (BirationalMap.refl X) = 0 := by
  have h := divisorClass_trans 𝕜 (BirationalMap.refl X) (BirationalMap.refl X)
  rw [BirationalMap.refl_trans] at h
  simpa using h

/- The divisor class of the inverse of a birational map over `𝕜` is the opposite class. -/
private theorem divisorClass_symm {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y]
    (φ : X.BirationalMap Y) [φ.IsOver (Spec (.of 𝕜))] :
    divisorClass 𝕜 φ.symm = -divisorClass 𝕜 φ := by
  have h := divisorClass_trans 𝕜 φ φ.symm
  have e : φ.trans φ.symm = BirationalMap.refl X := BirationalMap.symm_trans_self_id φ.symm
  rw [e, divisorClass_refl] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/- Conjugating by a birational map over `𝕜` does not change the divisor class. -/
private theorem divisorClass_conj {X Y : Scheme.{0}} [Variety 𝕜 X] [Variety 𝕜 Y]
    (α : X.BirationalMap Y) [α.IsOver (Spec (.of 𝕜))] (g : Y.BirationalMap Y)
    [g.IsOver (Spec (.of 𝕜))] :
    divisorClass 𝕜 (α.trans (g.trans α.symm)) = divisorClass 𝕜 g := by
  rw [divisorClass_trans, divisorClass_trans, divisorClass_symm]
  abel

/- A birational automorphism over `𝕜` of a variety birational to `𝔸ⁿ` over `𝕜` with nonzero
divisor class gives a Cremona map with nonzero divisor class. -/
private theorem exists_cr_divisorClass_ne_zero_of {n : ℕ} {X : Scheme.{0}} [Variety 𝕜 X]
    (α : (𝔸(Fin n; Spec (.of 𝕜))).BirationalMap X) [α.IsOver (Spec (.of 𝕜))]
    (g : X.BirationalMap X) [g.IsOver (Spec (.of 𝕜))] (hg : divisorClass 𝕜 g ≠ 0) :
    ∃ f : Cr 𝕜 n, divisorClass 𝕜 f.1 ≠ 0 :=
  ⟨⟨α.trans (g.trans α.symm), inferInstanceAs ((α.trans (g.trans α.symm)).IsOver _)⟩,
    by rw [divisorClass_conj]; exact hg⟩

section Affine

open Internal

private theorem isDivisorialOn_spec (R : CommRingCat.{0}) [IsDomain R]
    (v : ValuationSubring (Spec R).functionField) :
    IsDivisorialOn (Spec R) v ↔ AffineDivisor (algebraMap R (Spec R).functionField) v := by
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨x.asIdeal, x.isPrime, (idealHeight_eq_coheight R x).trans hx, fun z => ?_⟩
    change z ∈ v.toSubring ↔ _
    rw [he]
    exact affine_stalk R x z
  · rintro ⟨p, hp, ht, h⟩
    let x : Spec R := (⟨p, hp⟩ : PrimeSpectrum R)
    refine ⟨x, (idealHeight_eq_coheight R x).symm.trans ht, ?_⟩
    ext z
    exact (h z).trans (affine_stalk R x z).symm

private theorem spec_defect (R : CommRingCat.{0}) [IsDomain R] [Variety 𝕜 (Spec R)]
    [Algebra 𝕜 (Spec R).functionField]
    (hbase : toFunctionField 𝕜 (Spec R) = algebraMap 𝕜 (Spec R).functionField)
    (hmem : ∀ a : 𝕜, algebraMap 𝕜 (Spec R).functionField a ∈
      (algebraMap R (Spec R).functionField).range)
    (e : (Spec R).functionField ≃ₐ[𝕜] (Spec R).functionField)
    (he : AffineDefect (algebraMap R (Spec R).functionField) e) :
    ∃ f : (Spec R).birationalAutOver (Spec (.of 𝕜)), divisorClass 𝕜 f.1 ≠ 0 := by
  let σ : (Spec R).functionField ≅ (Spec R).functionField := e.toRingEquiv.toCommRingCatIso
  have hσ : CommRingCat.ofHom (toFunctionField 𝕜 (Spec R)) ≫ σ.hom =
      CommRingCat.ofHom (toFunctionField 𝕜 (Spec R)) := by
    rw [hbase]
    ext a
    exact e.commutes a
  let φ := birOfIso 𝕜 σ hσ
  have hφ : φ.IsOver (Spec (.of 𝕜)) := isOver_ratMapOf 𝕜 σ.hom hσ
  have hh : (functionFieldMap φ.hom).hom = e.toRingEquiv.toRingHom :=
    congrArg CommRingCat.Hom.hom (functionFieldMap_ratMapOf 𝕜 σ.hom hσ)
  have hi : (functionFieldMap φ.symm.hom).hom = e.symm.toRingEquiv.toRingHom :=
    congrArg CommRingCat.Hom.hom (functionFieldMap_ratMapOf 𝕜 σ.inv
      (toFunctionField_comp_inv 𝕜 σ hσ))
  obtain ⟨v, hv, hn, hw⟩ := he
  refine ⟨⟨φ, hφ⟩, divisorClass_ne_zero_of_contracted 𝕜 φ (v := v) ?_ ?_⟩
  · exact ⟨(isDivisorialOn_spec R v).mpr hv, fun h => hn (by
      rw [← hh]; exact (isDivisorialOn_spec R _).mp h)⟩
  intro w h hc
  have hw₁ := (isDivisorialOn_spec R w).mp h.1
  have hw₂ : ¬ AffineDivisor (algebraMap R (Spec R).functionField)
      (w.comap e.symm.toRingEquiv.toRingHom) := by
    rw [← hi, ← isDivisorialOn_spec]
    exact h.2
  have hcontains {u : ValuationSubring (Spec R).functionField}
      (hu : AffineDivisor (algebraMap R (Spec R).functionField) u) (a : 𝕜) :
      algebraMap 𝕜 (Spec R).functionField a ∈ u := by
    obtain ⟨r, hr⟩ := hmem a
    rw [← hr]
    exact hu.mem r
  apply hw w hw₁ hw₂ (hcontains hv) (hcontains hw₁)
  have hv' : ∀ a : 𝕜, toFunctionField 𝕜 (Spec R) a ∈ v := by rw [hbase]; exact hcontains hv
  have hw' : ∀ a : 𝕜, toFunctionField 𝕜 (Spec R) a ∈ w := by rw [hbase]; exact hcontains hw₁
  rw [valType_of_mem 𝕜 _ hv', valType_of_mem 𝕜 _ hw'] at hc
  generalize toFunctionField 𝕜 (Spec R) = j at hv' hw' hc hbase
  subst j
  exact Quotient.exact hc.symm

set_option maxHeartbeats 600000 in
-- Matching the affine structure map with the two scalar towers on the generic stalk is costly.
private theorem exists_cr_of_affine_defect {n : ℕ} {R : Type} [CommRing R] [IsDomain R]
    [Algebra 𝕜 R] [Algebra.FiniteType 𝕜 R]
    (i : 𝔸(Fin n; Spec (.of 𝕜)) ≅ Spec (.of R))
    (hi : i.inv ≫ 𝔸(Fin n; Spec (.of 𝕜)) ↘ Spec (.of 𝕜) =
      Spec.map (CommRingCat.ofHom (algebraMap 𝕜 R)))
    (hd : ∀ (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra 𝕜 K]
      [IsScalarTower 𝕜 R K], ∃ e : K ≃ₐ[𝕜] K, AffineDefect (algebraMap R K) e) :
    ∃ f : Cr 𝕜 n, divisorClass 𝕜 f.1 ≠ 0 := by
  let S := CommRingCat.of R
  let X := Spec S
  let π := CommRingCat.ofHom (algebraMap 𝕜 R)
  let Xo : X.Over (Spec (.of 𝕜)) := ⟨Spec.map π⟩
  have hft : LocallyOfFiniteType (X ↘ Spec (.of 𝕜)) := by
    change LocallyOfFiniteType (Spec.map π)
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact (RingHom.finiteType_algebraMap.mpr inferInstance)
  let instV : Variety 𝕜 X := { over := Xo, locallyOfFiniteType := hft }
  let α := PartialIso.ofIso i
  have hα : α.IsOver (𝔸(Fin n; Spec (.of 𝕜)) ↘ Spec (.of 𝕜)) (X ↘ Spec (.of 𝕜)) := by
    have hi' : i.hom ≫ Spec.map π = 𝔸(Fin n; Spec (.of 𝕜)) ↘ Spec (.of 𝕜) :=
      (Iso.eq_inv_comp i).mp hi.symm
    change ((𝔸(Fin n; Spec (.of 𝕜))).topIso.hom ≫ i.hom ≫ (Spec (.of R)).topIso.inv) ≫
      (Spec (.of R)).topIso.hom ≫ Spec.map π = (𝔸(Fin n; Spec (.of 𝕜))).topIso.hom ≫
        𝔸(Fin n; Spec (.of 𝕜)) ↘ Spec (.of 𝕜)
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hi']
  have hα' := MotivicCocycle.isOver_toBirationalMap (𝕜 := 𝕜) α hα
  let algR : Algebra R X.functionField := instAlgebraCarrierFunctionFieldSpec S
  have frac : IsFractionRing R X.functionField := functionField_isFractionRing_of_affine S
  let ρ : 𝕜 →+* X.functionField := (algebraMap R X.functionField).comp π.hom
  let alg := ρ.toAlgebra
  have tower : IsScalarTower 𝕜 R X.functionField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hbase : toFunctionField 𝕜 (Spec S) = algebraMap 𝕜 X.functionField := by
    unfold toFunctionField
    change ((Scheme.ΓSpecIso _).inv ≫ (Spec.map π).appTop ≫ X.germToFunctionField ⊤).hom = ρ
    rw [specMap_appTop]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  obtain ⟨e, he⟩ := hd X.functionField
  obtain ⟨g, hg⟩ := spec_defect 𝕜 S hbase (fun a => ⟨π.hom a, rfl⟩) e he
  exact exists_cr_divisorClass_ne_zero_of 𝕜 α.toBirationalMap g.1 hg

open Internal.Quintic

private theorem affine_polynomial_iso {n : ℕ} {σ : Type} (j : σ ≃ Fin n) :
    ∃ i : 𝔸(Fin n; Spec (.of 𝕜)) ≅ Spec (.of (MvPolynomial σ 𝕜)),
      i.inv ≫ 𝔸(Fin n; Spec (.of 𝕜)) ↘ Spec (.of 𝕜) =
        Spec.map (CommRingCat.ofHom (algebraMap 𝕜 (MvPolynomial σ 𝕜))) := by
  let e := MvPolynomial.renameEquiv 𝕜 j
  let g := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  refine ⟨AffineSpace.SpecIso (Fin n) (.of 𝕜) ≪≫ g, ?_⟩
  rw [Iso.trans_inv, Category.assoc]
  erw [AffineSpace.SpecIso_inv_over (n := Fin n) (.of 𝕜)]
  change Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  congr 1
  ext a : 2
  exact e.symm.commutes a

private theorem exists_distinct_twists {τ : Type} [Infinite 𝕜]
    (a : 𝕜) (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    (h₄ : (model a).c₄ ≠ 0) (h₆ : (model a).c₆ ≠ 0) :
    ∃ (s : Polynomial 𝕜) (_ : SimpleTwist s),
      let S := s.toMvPolynomial (@none τ)
      ∀ (P : Ideal (CoordRing 𝕜 (Option τ))) [_p : P.IsPrime]
        [_q : (Ideal.span {form E a S, form N a S}).IsPrime],
        GenericComponent (form D a S) (form F a S) P →
        MvPolynomial.X (.inl 1) ∉ P →
        (∀ c : 𝕜, MvPolynomial.X (.inl 0) - MvPolynomial.C c ∉ P) →
        ¬ Nonempty (RuledField P ≃ₐ[𝕜] RuledField (Ideal.span {form E a S, form N a S})) := by
  obtain ⟨s, hs, hsep⟩ := separating_polynomial ha hΔ h₄ h₆
  refine ⟨s, hs, ?_⟩
  intro S P _ _ hgen hv hx
  rintro ⟨e⟩
  exact hsep _ (Centre.right_field τ ha hs) ((Centre.left_field ha hs hgen hv hx).equiv e)

private theorem exists_separate_components {τ : Type} [Infinite 𝕜]
    (a : 𝕜) (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    (h₄ : (model a).c₄ ≠ 0) (h₆ : (model a).c₆ ≠ 0) :
    ∃ s : MvPolynomial (Option τ) 𝕜, s ≠ 0 ∧ s + 1 ≠ 0 ∧ SeparateComponents a s := by
  obtain ⟨s, hs, hn⟩ := exists_distinct_twists 𝕜 (τ := τ) a ha hΔ h₄ h₆
  obtain ⟨h₀, h₁⟩ := toMvPolynomial_ne τ hs
  have hp := right_prime τ ha hs
  obtain ⟨P, hP, hgen, hv, hav, hx⟩ := left_component τ ha hs
  exact ⟨s.toMvPolynomial (@none τ), h₀, h₁, hp, P, hP, hgen, hv, hav, hx, hn P hgen hv hx⟩

end Affine

/- **A Cremona map with nonzero divisor class.** For `n ≥ 4` and an infinite field `𝕜`, some
element of `Cr 𝕜 n` has nonzero divisor class. -/
private theorem exists_divisorClass_ne_zero {n : ℕ} (hn : 4 ≤ n) [Infinite 𝕜] :
    ∃ f : Cr 𝕜 n, divisorClass 𝕜 f.1 ≠ 0 := by
  let τ := Fin (n - 4)
  let σ := Option τ
  have e : 3 + (n - 4 + 1) = n := by omega
  let j : Internal.Quintic.Vars σ ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl _) (finSuccEquiv (n - 4)).symm).trans
      (finSumFinEquiv.trans (finCongr e))
  obtain ⟨i, hi⟩ := affine_polynomial_iso 𝕜 j
  obtain ⟨a, ha, hΔ, h₄, h₆⟩ := Internal.Quintic.exists_model 𝕜
  obtain ⟨s, hs, hs', hc⟩ := exists_separate_components 𝕜 (τ := τ) a ha hΔ h₄ h₆
  have hd := Internal.Quintic.separated_of_components ha hΔ hc
  obtain ⟨φ, hφ⟩ := Internal.Quintic.exists_related_equiv a s hs hs'
  apply exists_cr_of_affine_defect 𝕜 i hi
  intro K _ _ _ _ _
  let R := MvPolynomial (Internal.Quintic.Vars σ) 𝕜
  let idR : R ≃ₐ[𝕜] R := AlgEquiv.refl
  let b : K ≃ₐ[𝕜] Internal.Quintic.Ambient 𝕜 σ := IsFractionRing.algEquivOfAlgEquiv idR
  refine ⟨(b.trans φ).trans b.symm, Internal.AffineDefect.transport (algebraMap R K) b φ ?_⟩
  have hb : b.toRingEquiv.toRingHom.comp (algebraMap R K) =
      algebraMap R (Internal.Quintic.Ambient 𝕜 σ) := by
    apply RingHom.ext
    intro r
    exact IsFractionRing.algEquivOfAlgEquiv_algebraMap idR r
  rw [hb]
  exact Internal.Quintic.defect_of_separation (Internal.Quintic.isRelPrime_D_F a s ha) hd φ hφ

/- For `n ≥ 4` and an infinite field `𝕜`, some motivic cocycle with values in the free abelian
group on birational types is nontrivial on some element of `Cr 𝕜 n`. -/
private theorem exists_motivicCocycle_ne_one {n : ℕ} (hn : 4 ≤ n) [Infinite 𝕜] :
    ∃ (c : MotivicCocycle 𝕜 (Multiplicative (FreeAbelianGroup (BirType 𝕜)))) (f : Cr 𝕜 n),
      c.toFun f.1 ≠ 1 := by
  obtain ⟨c, hc⟩ := exists_divisorCocycle 𝕜
  obtain ⟨f, hf⟩ := exists_divisorClass_ne_zero 𝕜 hn
  refine ⟨c, f, ?_⟩
  rw [hc]
  exact fun h => hf (Multiplicative.ofAdd.injective h)

/-- Over any infinite field `𝕜`, the pseudo-regularizable elements do not generate `Cr 𝕜 n`
when `4 ≤ n`. -/
private theorem not_genByPseudoRegularizable_of_four_le {n : ℕ} (hn : 4 ≤ n) [Infinite 𝕜] :
    ¬ GenByPseudoRegularizable 𝕜 n := by
  obtain ⟨c, f, hf⟩ := exists_motivicCocycle_ne_one 𝕜 hn
  exact not_genByPseudoRegularizable_of_motivicCocycle 𝕜 c f hf

end Internal

@[expose] public section

/--
**$\mathrm{Cr}_n$ of a subfield of $\mathbb{C}$ is not generated by pseudo-regularizable
elements for $n \ge 4$.** Let $k$ be a subfield of $\mathbb{C}$ and let $n \ge 4$. The Cremona group
$\mathrm{Cr}_n(k)$, the group of birational automorphisms of affine $n$-space over $k$, is not
generated by its pseudo-regularizable elements.

This is Theorem 1.2 (2) of Lin and Shinder.

Source: H.-Y. Lin and E. Shinder, `Motivic invariants of birational maps`, Annals of Math, 199 (1) 2024. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2024-199-1-MotivicInvariants.lean Via leanprover/lean-eval@38361be, problem `annals_motivic_invariants`.
-/
theorem theorem_1_2_2 {n : ℕ} (hn : 4 ≤ n) (𝕜 : Subfield ℂ) :
    ¬ GenByPseudoRegularizable 𝕜 n :=
  Internal.not_genByPseudoRegularizable_of_four_le 𝕜 hn

/--
**$\mathrm{Cr}_n$ of an infinite field is not generated by pseudo-regularizable elements for
$n \ge 5$.** Let $k$ be an infinite field and let $n \ge 5$. The Cremona group $\mathrm{Cr}_n(k)$,
the group of birational automorphisms of affine $n$-space over $k$, is not generated by its
pseudo-regularizable elements.

This is Theorem 1.2 (3) of Lin and Shinder.

Source: H.-Y. Lin and E. Shinder, `Motivic invariants of birational maps`, Annals of Math, 199 (1) 2024. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2024-199-1-MotivicInvariants.lean Via leanprover/lean-eval@38361be, problem `annals_motivic_invariants`.
-/
theorem theorem_1_2_3 {n : ℕ} (hn : 5 ≤ n) [Infinite 𝕜] :
    ¬ GenByPseudoRegularizable 𝕜 n :=
  Internal.not_genByPseudoRegularizable_of_four_le 𝕜 (by omega)

end

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants
