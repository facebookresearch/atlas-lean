/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

StacksFrontier/Homology/Injectives/KInjective/Enlargement.lean (AxiomMath/Stacks).
Revision: ea58435651f8d008abd1b5ec5e534e75a56957bb
https://github.com/AxiomMath/Stacks
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
SPDX-License-Identifier: Apache-2.0
Upstream project authors (formalization.yaml): Kenny Lau, Brian Nugent,
Ashvin A. Swaminathan, Yunzhou Xie.
The pinned upstream file contains no file-specific copyright or author notice.
Adapted proof/source and API port by Toskua.
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import MathlibExt.CategoryTheory.Abelian.GrothendieckCategory.InjectiveEmbedding
public import MathlibExt.Algebra.Homology.HomologicalComplex.EndpointCofreeAdjunction
public import MathlibExt.Algebra.Homology.ShortComplex.CokernelSequence

/-!
# Functorial injective enlargement of complexes

Let `C` be a Grothendieck abelian category. Tag 079N produces a functor
`N : CochainComplex C ℤ ⥤ CochainComplex C ℤ` together with a natural transformation `j : 𝟭 ⟶ N`
which is a termwise monomorphism and a quasi-isomorphism, and such that in every degree `n` the map
`M ^ n ⟶ N (M) ^ n` factors through an injective subobject of `N (M) ^ n`.

A Grothendieck abelian category factors every morphism functorially as a monomorphism followed by a
morphism having the right lifting property with respect to all monomorphisms; applying this to
`X ⟶ 0` gives a functorial injective embedding `X ⟶ I (X)`. Out of it one builds the complex
`J (M)` with terms `J (M) ^ n = I (M ^ n) ⊕ I (M ^ (n + 1))` and the differential which is the
identity from the second summand in degree `n` to the first summand in degree `n + 1`; its terms
are injective and the map `u : M ⟶ J(M)` has degree components
`⟨iₙ, dₙ ≫ iₙ₊₁⟩`, a termwise monomorphism. With `Q(M) = J(M)/M` and the quotient map
`v : J(M) ⟶ Q(M)`, the enlargement is
the mapping cocone `N (M) = C (v) [-1]`, and `j` is the lift of `u` along `v`. There is a short
exact sequence `0 ⟶ M ⟶ N (M) ⟶ W (M) ⟶ 0` whose third term is the mapping cocone `W (M)` of the
identity of `Q (M)`.

## Main definitions

* `CategoryTheory.IsGrothendieckAbelian.FunctorialEmbedding.embedding` and `unit`:
  the single canonical functorial injective embedding `X ⟶ I(X)`.
* `CochainComplex.injectiveEnvelope`: the functor `M ↦ J (M)`, with terms injective.
* `CochainComplex.injectiveEnlargement`: the functor `M ↦ N (M)` of the source.
* `CochainComplex.FunctorialInjectiveEnlargement`: the data asserted by Tag 079N.

## Main results

* `CochainComplex.exists_functorialInjectiveEnlargement`: a Grothendieck abelian category admits
  a functorial injective enlargement of cochain complexes.
* The existing `ShortComplex.ShortExact.quasiIso_f_iff` gives a quasi-isomorphism
  as the first map of a short exact sequence when its third term is acyclic.
* `CochainComplex.acyclic_mappingCocone_id`: the mapping cocone of an identity is acyclic.

## Implementation notes

Mathlib's mapping cocone is used rather than a hand-rolled complex with a shifted summand: its
components are indexed by explicit degrees together with proofs relating them, which keeps all the
index bookkeeping of the construction out of the definitions. Two extensionality lemmas for mapping
cocones (`mappingCocone_hom_ext` for morphisms of complexes and `mappingCocone_X_hom_ext`,
`mappingCocone_X_hom_ext'` in a single degree) are proved from `CochainComplex.mappingCocone.id_X`;
they are what replaces the degreewise matrix calculus.

## References

* [Stacks Project, Tag 079N](https://stacks.math.columbia.edu/tag/079N)
-/

@[expose] public noncomputable section

open CategoryTheory Limits ZeroObject CochainComplex
open CategoryTheory.IsGrothendieckAbelian.FunctorialEmbedding

universe w v u

namespace CochainComplex

section General

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]


omit [HasBinaryBiproducts A] in
/-- A cochain complex which becomes a zero object in the homotopy category is acyclic. It holds
in any preadditive category with homology. -/
lemma acyclic_of_isZero_quotient_obj [CategoryWithHomology A] (K : CochainComplex A ℤ)
    (hK : IsZero ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) : K.Acyclic := by
  have h : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (𝟙 K) =
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map 0 := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact hK.eq_of_src _ _
  have ho := HomotopyCategory.homotopyOfEq _ _ h
  intro n
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← HomologicalComplex.homologyMap_id, ho.homologyMap_eq n]
  simp

variable {K L : CochainComplex A ℤ} (φ : K ⟶ L)

/-- Two morphisms into a mapping cocone which have the same two components are equal.
It holds in any preadditive category with binary biproducts. -/
lemma mappingCocone_hom_ext {M : CochainComplex A ℤ} (a b : M ⟶ mappingCocone φ)
    (hfst : ∀ n, a.f n ≫ (mappingCocone.fst φ).f n = b.f n ≫ (mappingCocone.fst φ).f n)
    (hsnd : ∀ n, a.f n ≫ (mappingCocone.snd φ).v n (n - 1) (by omega) =
      b.f n ≫ (mappingCocone.snd φ).v n (n - 1) (by omega)) :
    a = b := by
  ext n
  have hid := mappingCocone.id_X φ n (n - 1) (by omega)
  rw [← Category.comp_id (a.f n), ← hid, ← Category.comp_id (b.f n), ← hid]
  simp only [Preadditive.comp_add, ← Category.assoc, hfst n, hsnd n]

/-- Two morphisms into a term of a mapping cocone which have the same two components are equal.
It holds in any preadditive category with binary biproducts. -/
lemma mappingCocone_X_hom_ext {K L : CochainComplex A ℤ} (φ : K ⟶ L) {T : A} (n : ℤ)
    (a b : T ⟶ (mappingCocone φ).X n)
    (hfst : a ≫ (mappingCocone.fst φ).f n = b ≫ (mappingCocone.fst φ).f n)
    (hsnd : a ≫ (mappingCocone.snd φ).v n (n - 1) (by omega) =
      b ≫ (mappingCocone.snd φ).v n (n - 1) (by omega)) :
    a = b := by
  have hid := mappingCocone.id_X φ n (n - 1) (by omega)
  rw [← Category.comp_id a, ← hid, ← Category.comp_id b, ← hid]
  simp only [Preadditive.comp_add, ← Category.assoc, hfst, hsnd]

/-- Two morphisms out of a term of a mapping cocone which agree on both inclusions are equal.
It holds in any preadditive category with binary biproducts. -/
lemma mappingCocone_X_hom_ext' {K L : CochainComplex A ℤ} (φ : K ⟶ L) {T : A} (n : ℤ)
    (a b : (mappingCocone φ).X n ⟶ T)
    (hinl : (mappingCocone.inl φ).v n n (add_zero n) ≫ a =
      (mappingCocone.inl φ).v n n (add_zero n) ≫ b)
    (hinr : ((mappingCocone.inr φ).val).v (n - 1) n (by omega) ≫ a =
      ((mappingCocone.inr φ).val).v (n - 1) n (by omega) ≫ b) :
    a = b := by
  have hid := mappingCocone.id_X φ n (n - 1) (by omega)
  rw [← Category.id_comp a, ← hid, ← Category.id_comp b, ← hid]
  simp only [Preadditive.add_comp, Category.assoc, hinl, hinr]

/-- The mapping cocone of an identity is acyclic. It holds in any preadditive category with
binary biproducts and homology. -/
lemma acyclic_mappingCocone_id [CategoryWithHomology A] (Q : CochainComplex A ℤ) :
    (mappingCocone (𝟙 Q)).Acyclic := by
  have h1 : IsZero ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj
      (mappingCone (𝟙 Q))) := by
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
      HomotopyCategory.eq_of_homotopy _ _ (mappingCone.homotopyToZeroOfId Q),
      CategoryTheory.Functor.map_zero]
  refine acyclic_of_isZero_quotient_obj _ (IsZero.of_iso ?_
    (((HomotopyCategory.quotient A (ComplexShape.up ℤ)).commShiftIso (-1 : ℤ)).app
      (mappingCone (𝟙 Q))))
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 (((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj
        (mappingCone (𝟙 Q)))⟦(-1 : ℤ)⟧)
      = (CategoryTheory.shiftFunctor (HomotopyCategory A (ComplexShape.up ℤ))
          (-1 : ℤ)).map (𝟙 _) := by rw [CategoryTheory.Functor.map_id]
    _ = (CategoryTheory.shiftFunctor (HomotopyCategory A (ComplexShape.up ℤ))
          (-1 : ℤ)).map 0 := by rw [h1.eq_of_src (𝟙 _) 0]
    _ = 0 := CategoryTheory.Functor.map_zero _ _ _

end General

section General2

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]
  {K₁ L₁ K₂ L₂ : CochainComplex A ℤ}


/-- For a commuting square `(a,b)` between cochain maps, the degree-`n` cone map followed
by the first projection equals the original first projection followed by `a.f (n + 1)`.
It holds in any preadditive category with binary biproducts. -/
lemma mappingConeMap_f_fst (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (n : ℤ) :
    (mappingCone.map φ₁ φ₂ a b comm).f n ≫
        (mappingCone.fst φ₂).val.v n (n + 1) (by omega) =
      (mappingCone.fst φ₁).val.v n (n + 1) (by omega) ≫ a.f (n + 1) := by
  simp [mappingCone.map, mappingCone.desc_f, Category.assoc]

/-- For a commuting square `(a,b)` between cochain maps, the degree-`n` cone map followed
by the second projection equals the original second projection followed by `b.f n`.
It holds in any preadditive category with binary biproducts. -/
lemma mappingConeMap_f_snd (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (n : ℤ) :
    (mappingCone.map φ₁ φ₂ a b comm).f n ≫
        (mappingCone.snd φ₂).v n n (by omega) =
      (mappingCone.snd φ₁).v n n (by omega) ≫ b.f n := by
  simp [mappingCone.map, mappingCone.desc_f, Category.assoc]

variable {K L : CochainComplex A ℤ}

/-- The degree-`n` first cocone projection is the degree-`n−1` first cone projection,
precomposed with the canonical degree identification for the shift by `−1`.
It holds in any preadditive category with binary biproducts. -/
lemma mappingCocone_fst_f (φ : K ⟶ L) (n : ℤ) :
    (mappingCocone.fst φ).f n =
      ((mappingCone φ).shiftFunctorObjXIso (-1) n (n - 1) (by omega)).hom ≫
        (mappingCone.fst φ).val.v (n - 1) n (by omega) := by
  change -((mappingCone.fst φ).val.leftShift (-1) 0 (by omega)).v n n (by omega) = _
  rw [(mappingCone.fst φ).val.leftShift_v (-1) 0 (by omega) n n (by omega) (n - 1) (by omega)]
  simp

/-- The degree-`n` second cocone coefficient is the degree-`n−1` second cone projection,
precomposed with the canonical degree identification for the shift by `−1`.
It holds in any preadditive category with binary biproducts. -/
lemma mappingCocone_snd_v (φ : K ⟶ L) (n : ℤ) :
    (mappingCocone.snd φ).v n (n - 1) (by omega) =
      ((mappingCone φ).shiftFunctorObjXIso (-1) n (n - 1) (by omega)).hom ≫
        (mappingCone.snd φ).v (n - 1) (n - 1) (by omega) := by
  dsimp [mappingCocone.snd]
  change ((mappingCone.snd φ).leftShift (-1) (-1) (by omega)).v n (n - 1) (by omega) = _
  rw [(mappingCone.snd φ).leftShift_v (-1) (-1) (by omega) n (n - 1) (by omega) (n - 1) (by omega)]
  simp [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_hom, Int.negOnePow_even 2 ⟨1, rfl⟩]

omit [HasBinaryBiproducts A] in
/-- The shift by `-1` of a morphism, composed with the identifications of the shifted terms. -/
private lemma shift_map_f_comp_shiftFunctorObjXIso {X Y : CochainComplex A ℤ} (g : X ⟶ Y) (n : ℤ) :
    ((CategoryTheory.shiftFunctor (CochainComplex A ℤ) (-1 : ℤ)).map g).f n ≫
        (Y.shiftFunctorObjXIso (-1) n (n - 1) (by omega)).hom =
      (X.shiftFunctorObjXIso (-1) n (n - 1) (by omega)).hom ≫ g.f (n - 1) :=
  by
  rw [shiftFunctorObjXIso, shiftFunctorObjXIso, CochainComplex.shiftFunctor_map_f']
  exact (HomologicalComplex.XIsoOfEq_hom_naturality g (show n + -1 = n - 1 by omega))

/-- The degree-`n` shifted cone map of a commuting square `(a,b)`, followed by the first
cocone projection, equals the original first cocone projection followed by `a.f n`.
It holds in any preadditive category with binary biproducts. -/
lemma shiftedConeMap_f_fst (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (n : ℤ) :
    ((CategoryTheory.shiftFunctor (CochainComplex A ℤ) (-1 : ℤ)).map
          (mappingCone.map φ₁ φ₂ a b comm)).f n ≫ (mappingCocone.fst φ₂).f n =
      (mappingCocone.fst φ₁).f n ≫ a.f n := by
  have h : (mappingCone.map φ₁ φ₂ a b comm).f (n - 1) ≫
        (mappingCone.fst φ₂).val.v (n - 1) n (by omega) =
      (mappingCone.fst φ₁).val.v (n - 1) n (by omega) ≫ a.f n := by
    convert mappingConeMap_f_fst φ₁ φ₂ a b comm (n - 1) <;> omega
  rw [mappingCocone_fst_f, mappingCocone_fst_f, ← Category.assoc,
    shift_map_f_comp_shiftFunctorObjXIso, Category.assoc, h]
  exact (Category.assoc _ _ _).symm

/-- The degree-`n` shifted cone map of a commuting square `(a,b)`, followed by the second
cocone projection, equals the original second cocone projection followed by `b.f (n−1)`.
It holds in any preadditive category with binary biproducts. -/
lemma shiftedConeMap_f_snd (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (n : ℤ) :
    ((CategoryTheory.shiftFunctor (CochainComplex A ℤ) (-1 : ℤ)).map
          (mappingCone.map φ₁ φ₂ a b comm)).f n ≫
        (mappingCocone.snd φ₂).v n (n - 1) (by omega) =
      (mappingCocone.snd φ₁).v n (n - 1) (by omega) ≫ b.f (n - 1) := by
  rw [mappingCocone_snd_v, mappingCocone_snd_v, ← Category.assoc,
    shift_map_f_comp_shiftFunctorObjXIso, Category.assoc, mappingConeMap_f_snd]
  exact (Category.assoc _ _ _).symm


end General2

section Construction


variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-! ### The canonical endpoint-cofree envelope `J` -/

/-- The functor `M ↦ J(M)` is the existing endpoint-cofree complex on the family
`Iₙ = embedding(M.X n)`. Its differential is the optional second projection followed by the
canonical successor identification and first inclusion. Every term is injective. -/
def injectiveEnvelope : CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  HomologicalComplex.forget C (ComplexShape.up ℤ) ⋙
    Functor.pi (fun _ : ℤ => embedding C) ⋙
    HomologicalComplex.endpointCofreeFunctor C (ComplexShape.up ℤ)

/-- The natural map `M → J(M)` has first coefficient `iₙ` and second coefficient
`dₙ ≫ iₙ₊₁`, transported by the canonical next-term identification. Thus its degree component
is the pair `⟨iₙ, dₙ ≫ iₙ₊₁⟩`, not a composite of those two arrows. -/
def injectiveEnvelopeι : 𝟭 (CochainComplex C ℤ) ⟶ injectiveEnvelope C where
  app M := HomologicalComplex.endpointCofreeHom M
    (fun n => (embedding C).obj (M.X n)) (fun n => (unit C).app (M.X n))
  naturality M N f := by
    change f ≫ HomologicalComplex.endpointCofreeHom N
        (fun n => (embedding C).obj (N.X n)) (fun n => (unit C).app (N.X n)) =
      HomologicalComplex.endpointCofreeHom M
        (fun n => (embedding C).obj (M.X n)) (fun n => (unit C).app (M.X n)) ≫
        HomologicalComplex.endpointCofreeMap (ComplexShape.up ℤ)
          (fun n => (embedding C).map (f.f n))
    rw [HomologicalComplex.endpointCofreeHom_precomp,
      HomologicalComplex.endpointCofreeHom_naturality]
    congr 1
    funext n
    exact (unit C).naturality (f.f n)

/-- Every term of the endpoint-cofree envelope is injective: it is a biproduct of the
chosen injective object in degree `n` and its canonically identified successor term. -/
instance (M : CochainComplex C ℤ) (n : ℤ) :
    Injective (((injectiveEnvelope C).obj M).X n) := by
  let I : ℤ → C := fun j => (embedding C).obj (M.X j)
  let e := HomologicalComplex.endpointCofreeNextTermIso I
    (show (ComplexShape.up ℤ).Rel n (n + 1) by simp)
  letI : Injective (HomologicalComplex.endpointCofreeNextTerm (ComplexShape.up ℤ) I n) :=
    Injective.of_iso e.symm (by
      dsimp only [I]
      infer_instance)
  change Injective (I n ⊞ HomologicalComplex.endpointCofreeNextTerm (ComplexShape.up ℤ) I n)
  infer_instance

/-- The component of `M → J(M)` is monic because its first cofree projection is the
component of the single canonical injective embedding unit. -/
instance (M : CochainComplex C ℤ) (n : ℤ) :
    Mono (((injectiveEnvelopeι C).app M).f n) := by
  change Mono ((HomologicalComplex.endpointCofreeHom M
    (fun j => (embedding C).obj (M.X j)) (fun j => (unit C).app (M.X j))).f n)
  exact mono_of_mono_fac (HomologicalComplex.endpointCofreeHom_fst M
    (fun j => (embedding C).obj (M.X j)) (fun j => (unit C).app (M.X j)) n)


/-! ### The quotient `Q(M) = J(M)/M` -/

/-- The map `Q(f)` is the native cokernel map induced by `f : M → N` and the cofree
envelope map `J(f)`, using the actual naturality square of `M → J(M)`. -/
def envelopeQuotientMap {M N : CochainComplex C ℤ} (f : M ⟶ N) :
    cokernel ((injectiveEnvelopeι C).app M) ⟶ cokernel ((injectiveEnvelopeι C).app N) :=
  cokernel.map ((injectiveEnvelopeι C).app M) ((injectiveEnvelopeι C).app N) f
    ((injectiveEnvelope C).map f) ((injectiveEnvelopeι C).naturality f).symm

/-- The functor `M ↦ Q(M) = J(M)/M`. -/
def injectiveEnvelopeQuotient : CochainComplex C ℤ ⥤ CochainComplex C ℤ where
  obj M := cokernel ((injectiveEnvelopeι C).app M)
  map := envelopeQuotientMap C
  map_id M := by simp [envelopeQuotientMap, cokernel.map_id]
  map_comp f g := by
    rw [← cancel_epi (cokernel.π ((injectiveEnvelopeι C).app _))]
    simp [envelopeQuotientMap, Category.assoc]

/-- The natural epimorphism `J ⟶ Q`. -/
def injectiveEnvelopeπ : injectiveEnvelope C ⟶ injectiveEnvelopeQuotient C where
  app M := cokernel.π ((injectiveEnvelopeι C).app M)
  naturality M N f := by simp [injectiveEnvelopeQuotient, envelopeQuotientMap]

/-- In every degree `n`, the sequence `0 ⟶ M ^ n ⟶ J(M) ^ n ⟶ Q(M) ^ n ⟶ 0` is short exact. -/
lemma envelopeShortComplex_shortExact_eval (M : CochainComplex C ℤ) (n : ℤ) :
    ((ShortComplex.cokernelSequence ((injectiveEnvelopeι C).app M)).map
      (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).ShortExact := by
  let f : Arrow (CochainComplex C ℤ) := Arrow.mk ((injectiveEnvelopeι C).app M)
  letI : Mono f.hom := HomologicalComplex.mono_of_mono_f f.hom (fun i => by
    change Mono (((injectiveEnvelopeι C).app M).f i)
    infer_instance)
  have hS : (ShortComplex.cokernelSequence f.hom).ShortExact := by
    simpa only [ShortComplex.cokernelSequenceFunctor_obj] using
      (ShortComplex.cokernelSequence_shortExact f)
  exact (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 hS n

/-- The map `J(M) ⟶ Q(M)` is an epimorphism in every degree. -/
instance (M : CochainComplex C ℤ) (n : ℤ) : Epi (((injectiveEnvelopeπ C).app M).f n) :=
  (envelopeShortComplex_shortExact_eval C M n).epi_g

/-! ### The enlargement `N(M) = cocone(J(M) ⟶ Q(M))` -/

/-- The enlargement map `N(f)` is the shift by `−1` of the native cone map of the square
`J(M) → Q(M)` to `J(N) → Q(N)`, with coefficients `J(f)` and `Q(f)`. -/
def enlargementMap {M N : CochainComplex C ℤ} (f : M ⟶ N) :
    mappingCocone ((injectiveEnvelopeπ C).app M) ⟶
      mappingCocone ((injectiveEnvelopeπ C).app N) :=
  (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).map
    (mappingCone.map ((injectiveEnvelopeπ C).app M) ((injectiveEnvelopeπ C).app N)
      ((injectiveEnvelope C).map f) ((injectiveEnvelopeQuotient C).map f)
      ((injectiveEnvelopeπ C).naturality f).symm)

/-- The functor `M ↦ N(M)`, the mapping cocone of `J(M) ⟶ Q(M)`. -/
def injectiveEnlargement : CochainComplex C ℤ ⥤ CochainComplex C ℤ where
  obj M := mappingCocone ((injectiveEnvelopeπ C).app M)
  map := enlargementMap C
  map_id M := by
    simp [enlargementMap, mappingCocone, mappingCone.map_id]
  map_comp f g := by
    simp only [enlargementMap, mappingCocone, Functor.map_comp]
    exact congrArg ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).map)
      (mappingCone.map_comp ((injectiveEnvelopeπ C).app _) ((injectiveEnvelopeπ C).app _)
        ((injectiveEnvelopeπ C).app _)
        ((injectiveEnvelope C).map f) ((injectiveEnvelopeQuotient C).map f)
        ((injectiveEnvelopeπ C).naturality f).symm
        ((injectiveEnvelope C).map g) ((injectiveEnvelopeQuotient C).map g)
        ((injectiveEnvelopeπ C).naturality g).symm)

/-- The first component of `enlargementMap C f` is the map `J(f)`. -/
@[reassoc]
lemma enlargementMap_f_fst {M N : CochainComplex C ℤ} (f : M ⟶ N) (n : ℤ) :
    (enlargementMap C f).f n ≫ (mappingCocone.fst ((injectiveEnvelopeπ C).app N)).f n =
      (mappingCocone.fst ((injectiveEnvelopeπ C).app M)).f n ≫
        ((injectiveEnvelope C).map f).f n :=
  shiftedConeMap_f_fst _ _ _ _ _ n

/-- The second component of `enlargementMap C f` is the map `Q(f)`. -/
@[reassoc]
lemma enlargementMap_f_snd {M N : CochainComplex C ℤ} (f : M ⟶ N) (n : ℤ) :
    (enlargementMap C f).f n ≫
        (mappingCocone.snd ((injectiveEnvelopeπ C).app N)).v n (n - 1) (by omega) =
      (mappingCocone.snd ((injectiveEnvelopeπ C).app M)).v n (n - 1) (by omega) ≫
        ((injectiveEnvelopeQuotient C).map f).f (n - 1) :=
  shiftedConeMap_f_snd _ _ _ _ _ n

/-- The map `M → N(M)` is the native cocone lift with first coefficient `u : M → J(M)`
and second coefficient zero. The quotient relation `u ≫ π = 0` supplies its chain-map law. -/
def enlargementι (M : CochainComplex C ℤ) :
    M ⟶ mappingCocone ((injectiveEnvelopeπ C).app M) :=
  mappingCocone.lift ((injectiveEnvelopeπ C).app M) ((injectiveEnvelopeι C).app M) 0 (by
    simp only [HomComplex.δ_zero, zero_add]
    change HomComplex.Cochain.ofHom ((injectiveEnvelopeι C).app M ≫
      cokernel.π ((injectiveEnvelopeι C).app M)) = 0
    rw [cokernel.condition ((injectiveEnvelopeι C).app M)]
    simp)

/-- The first component of `M ⟶ N(M)` is the map `M ⟶ J(M)`. -/
@[reassoc]
lemma enlargementι_f_fst (M : CochainComplex C ℤ) (n : ℤ) :
    (enlargementι C M).f n ≫ (mappingCocone.fst ((injectiveEnvelopeπ C).app M)).f n =
      ((injectiveEnvelopeι C).app M).f n :=
  mappingCocone.lift_f_fst_f _ _ _ _ n

/-- The second component of `M ⟶ N(M)` is zero. -/
@[reassoc]
lemma enlargementι_f_snd (M : CochainComplex C ℤ) (n : ℤ) :
    (enlargementι C M).f n ≫
      (mappingCocone.snd ((injectiveEnvelopeπ C).app M)).v n (n - 1) (by omega) = 0 :=
  (mappingCocone.lift_f_snd_v _ _ _ _ n (n - 1) (by omega)).trans (by simp)

/-- The natural transformation `𝟭 → N` has the cocone components `(u,0)` in each complex;
its first projection is the cofree embedding and its shifted second projection is zero. -/
def injectiveEnlargementι : 𝟭 (CochainComplex C ℤ) ⟶ injectiveEnlargement C where
  app M := enlargementι C M
  naturality M N f := by
    refine mappingCocone_hom_ext _ _ _ (fun n => ?_) (fun n => ?_)
    · dsimp only [injectiveEnlargement]
      simpa only [HomologicalComplex.comp_f, Category.assoc, Functor.id_map,
        enlargementι_f_fst, enlargementMap_f_fst, enlargementι_f_fst_assoc] using
        congrArg (fun z : M ⟶ (injectiveEnvelope C).obj N => z.f n)
          ((injectiveEnvelopeι C).naturality f)
    · dsimp only [injectiveEnlargement]
      simp only [HomologicalComplex.comp_f, Category.assoc, Functor.id_map,
        enlargementι_f_snd, enlargementMap_f_snd, enlargementι_f_snd_assoc,
        Limits.zero_comp, Limits.comp_zero]


/-! ### The cokernel of the enlargement and the short exact sequence -/

/-- The projection from the enlargement onto the mapping cocone of the identity of `Q(M)`. -/
def enlargementπ (M : CochainComplex C ℤ) :
    mappingCocone ((injectiveEnvelopeπ C).app M) ⟶
      mappingCocone (𝟙 ((injectiveEnvelopeQuotient C).obj M)) :=
  (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).map
    (mappingCone.map ((injectiveEnvelopeπ C).app M)
      (𝟙 ((injectiveEnvelopeQuotient C).obj M)) ((injectiveEnvelopeπ C).app M)
      (𝟙 ((injectiveEnvelopeQuotient C).obj M)) (by simp))

/-- The first component of `enlargementπ C M` is the first component of `N(M)` followed by the
map `J(M) ⟶ Q(M)`. -/
@[reassoc]
lemma enlargementπ_f_fst (M : CochainComplex C ℤ) (n : ℤ) :
    (enlargementπ C M).f n ≫
        (mappingCocone.fst (𝟙 ((injectiveEnvelopeQuotient C).obj M))).f n =
      (mappingCocone.fst ((injectiveEnvelopeπ C).app M)).f n ≫
        ((injectiveEnvelopeπ C).app M).f n :=
  shiftedConeMap_f_fst _ _ _ _ _ n

/-- The second component of `enlargementπ C M` is the second component of `N(M)`. -/
@[reassoc]
lemma enlargementπ_f_snd (M : CochainComplex C ℤ) (n : ℤ) :
    (enlargementπ C M).f n ≫
        (mappingCocone.snd (𝟙 ((injectiveEnvelopeQuotient C).obj M))).v n (n - 1) (by omega) =
      (mappingCocone.snd ((injectiveEnvelopeπ C).app M)).v n (n - 1) (by omega) := by
  have h := shiftedConeMap_f_snd ((injectiveEnvelopeπ C).app M)
    (𝟙 ((injectiveEnvelopeQuotient C).obj M)) ((injectiveEnvelopeπ C).app M)
    (𝟙 ((injectiveEnvelopeQuotient C).obj M)) (by simp) n
  simp only [HomologicalComplex.id_f, Category.comp_id] at h
  exact h

/-- On the first summand, `enlargementπ C M` is `J(M) ^ n ⟶ Q(M) ^ n` followed by the first
inclusion of the mapping cocone of the identity of `Q(M)`. -/
lemma inl_comp_enlargementπ (M : CochainComplex C ℤ) (n : ℤ) :
    (mappingCocone.inl ((injectiveEnvelopeπ C).app M)).v n n (add_zero n) ≫
        (enlargementπ C M).f n =
      ((injectiveEnvelopeπ C).app M).f n ≫
        (mappingCocone.inl (𝟙 ((injectiveEnvelopeQuotient C).obj M))).v n n (add_zero n) := by
  refine mappingCocone_X_hom_ext _ n _ _ ?_ ?_
  · simp [enlargementπ_f_fst]
  · simp [enlargementπ_f_snd]

/-- On the second summand, `enlargementπ C M` is the second inclusion of the mapping cocone of the
identity of `Q(M)`. -/
lemma inr_comp_enlargementπ (M : CochainComplex C ℤ) (n : ℤ) :
    ((mappingCocone.inr ((injectiveEnvelopeπ C).app M)).val).v (n - 1) n (by omega) ≫
        (enlargementπ C M).f n =
      ((mappingCocone.inr (𝟙 ((injectiveEnvelopeQuotient C).obj M))).val).v (n - 1) n
        (by omega) := by
  refine mappingCocone_X_hom_ext _ n _ _ ?_ ?_
  · simp [enlargementπ_f_fst]
  · simp [enlargementπ_f_snd]

/-- In degree `n`, the map `M ⟶ N(M)` is `M ^ n ⟶ J(M) ^ n` followed by the first inclusion of the
mapping cocone. -/
lemma enlargementι_f_eq (M : CochainComplex C ℤ) (n : ℤ) :
    (enlargementι C M).f n = ((injectiveEnvelopeι C).app M).f n ≫
      (mappingCocone.inl ((injectiveEnvelopeπ C).app M)).v n n (add_zero n) := by
  refine mappingCocone_X_hom_ext _ n _ _ ?_ ?_
  · simp [enlargementι_f_fst]
  · simp [enlargementι_f_snd]

/-- The composite `M ⟶ N(M) ⟶ W(M)` is zero. -/
lemma enlargementι_comp_π (M : CochainComplex C ℤ) :
    enlargementι C M ≫ enlargementπ C M = 0 := by
  refine mappingCocone_hom_ext _ _ _ (fun n => ?_) (fun n => ?_)
  · simp only [HomologicalComplex.comp_f, Category.assoc, enlargementπ_f_fst,
      enlargementι_f_fst_assoc, HomologicalComplex.zero_f, Limits.zero_comp]
    rw [← HomologicalComplex.comp_f]
    change (((injectiveEnvelopeι C).app M ≫
      cokernel.π ((injectiveEnvelopeι C).app M)).f n) = 0
    rw [cokernel.condition ((injectiveEnvelopeι C).app M), HomologicalComplex.zero_f]
  · simp only [HomologicalComplex.comp_f, Category.assoc, enlargementπ_f_snd,
      enlargementι_f_snd, HomologicalComplex.zero_f, Limits.zero_comp]

/-- The short complex `M ⟶ N(M) ⟶ W(M)`, where `W(M)` is the mapping cocone of the identity of
`Q(M)`. -/
def enlargementShortComplex (M : CochainComplex C ℤ) : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (enlargementι C M) (enlargementπ C M) (enlargementι_comp_π C M)

/-- In every degree `n`, the sequence `0 ⟶ M ^ n ⟶ N(M) ^ n ⟶ W(M) ^ n ⟶ 0` is short exact. -/
lemma enlargementShortComplex_shortExact_eval (M : CochainComplex C ℤ) (n : ℤ) :
    ((enlargementShortComplex C M).map
      (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).ShortExact := by
  have hSES := envelopeShortComplex_shortExact_eval C M n
  have := hSES.epi_g
  have hmono : Mono ((enlargementι C M).f n) := mono_of_mono_fac (enlargementι_f_fst C M n)
  have hepi : Epi ((enlargementπ C M).f n) := by
    refine ⟨fun s t ht => mappingCocone_X_hom_ext' _ n s t ?_ ?_⟩
    · refine (cancel_epi (((injectiveEnvelopeπ C).app M).f n)).1 ?_
      rw [← Category.assoc, ← Category.assoc, ← inl_comp_enlargementπ, Category.assoc,
        Category.assoc, ht]
    · rw [← inr_comp_enlargementπ, Category.assoc, Category.assoc, ht]
  have hexact : ∀ {T : C} (k : (mappingCocone ((injectiveEnvelopeπ C).app M)).X n ⟶ T),
      (enlargementι C M).f n ≫ k = 0 → { l // (enlargementπ C M).f n ≫ l = k } := by
    intro T k hk
    have hk1 : ((injectiveEnvelopeι C).app M).f n ≫
        ((mappingCocone.inl ((injectiveEnvelopeπ C).app M)).v n n (add_zero n) ≫ k) = 0 := by
      rw [← Category.assoc, ← enlargementι_f_eq, hk]
    have hgd : ((injectiveEnvelopeπ C).app M).f n ≫ hSES.exact.desc _ hk1 =
        (mappingCocone.inl ((injectiveEnvelopeπ C).app M)).v n n (add_zero n) ≫ k :=
      hSES.exact.g_desc _ hk1
    set d : ((injectiveEnvelopeQuotient C).obj M).X n ⟶ T := hSES.exact.desc
      ((mappingCocone.inl ((injectiveEnvelopeπ C).app M)).v n n (add_zero n) ≫ k) hk1 with hd
    set l := (mappingCocone.fst (𝟙 ((injectiveEnvelopeQuotient C).obj M))).f n ≫ d +
      (mappingCocone.snd (𝟙 ((injectiveEnvelopeQuotient C).obj M))).v n (n - 1) (by omega) ≫
        (((mappingCocone.inr ((injectiveEnvelopeπ C).app M)).val).v (n - 1) n (by omega) ≫ k)
      with hl
    have e1 : (mappingCocone.inl
        (𝟙 ((injectiveEnvelopeQuotient C).obj M))).v n n (add_zero n) ≫ l = d := by
      have h1 := mappingCocone.inl_v_fst_f (𝟙 ((injectiveEnvelopeQuotient C).obj M)) n
      have h2 := mappingCocone.inl_v_snd_v
        (𝟙 ((injectiveEnvelopeQuotient C).obj M)) n (n - 1) (by omega)
      rw [hl, Preadditive.comp_add, ← Category.assoc _ _ d, h1, Category.id_comp,
        ← Category.assoc, ← Category.assoc, h2, Limits.zero_comp, Limits.zero_comp, add_zero]
    have e2 : ((mappingCocone.inr
          (𝟙 ((injectiveEnvelopeQuotient C).obj M))).val).v (n - 1) n (by omega) ≫ l =
        ((mappingCocone.inr ((injectiveEnvelopeπ C).app M)).val).v (n - 1) n (by omega) ≫ k := by
      have h1 := mappingCocone.inr_v_fst_f
        (𝟙 ((injectiveEnvelopeQuotient C).obj M)) (n - 1) n (by omega)
      have h2 := mappingCocone.inr_v_snd_v
        (𝟙 ((injectiveEnvelopeQuotient C).obj M)) (n - 1) n (by omega)
      rw [hl, Preadditive.comp_add, ← Category.assoc _ _ d, h1, Limits.zero_comp, zero_add,
        ← Category.assoc, h2, Category.id_comp]
    refine ⟨l, mappingCocone_X_hom_ext' _ n _ _ ?_ ?_⟩
    · rw [← Category.assoc, inl_comp_enlargementπ, Category.assoc, e1]
      exact hgd
    · rw [← Category.assoc, inr_comp_enlargementπ, e2]
  have : Epi ((enlargementShortComplex C M).map
      (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).g := hepi
  exact { exact := ShortComplex.exact_of_g_is_cokernel _
            (CokernelCofork.IsColimit.ofπ' _ _ (fun k hk => hexact k hk))
          mono_f := hmono
          epi_g := hepi }

/-- The sequence `0 ⟶ M ⟶ N(M) ⟶ W(M) ⟶ 0` is short exact. -/
lemma enlargementShortComplex_shortExact (M : CochainComplex C ℤ) :
    (enlargementShortComplex C M).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (enlargementShortComplex_shortExact_eval C M)

end Construction

/-! ### The statement of Stacks 079N -/

section Statement

variable (C : Type u) [Category.{v} C] [Abelian C]

omit [Abelian C] in
/-- An endofunctor on integer cochain complexes with a natural degreewise monic
quasi-isomorphism from the identity. In every degree that map factors through an injective
subobject of the corresponding enlarged term; injectivity of the whole term is not assumed.
The notion makes sense in any category with zero morphisms and homology. -/
structure FunctorialInjectiveEnlargement [HasZeroMorphisms C] [CategoryWithHomology C] where
  /-- The functorial enlargement of a complex. -/
  functor : CochainComplex C ℤ ⥤ CochainComplex C ℤ
  /-- The natural map from a complex to its enlargement. -/
  inclusion : Functor.id (CochainComplex C ℤ) ⟶ functor
  /-- The inclusion is a monomorphism in every degree. -/
  mono_f : ∀ (M : CochainComplex C ℤ) (n : ℤ), Mono ((inclusion.app M).f n)
  /-- The inclusion is a quasi-isomorphism. -/
  quasiIso : ∀ M : CochainComplex C ℤ, QuasiIso (inclusion.app M)
  /-- In each degree the inclusion factors through an injective subobject of the
  corresponding term of the enlargement. -/
  factors_through_injective_subobject :
    ∀ (M : CochainComplex C ℤ) (n : ℤ),
      ∃ (I : C), Injective I ∧
        ∃ (toI : M.X n ⟶ I) (into : I ⟶ (functor.obj M).X n),
          Mono into ∧ toI ≫ into = (inclusion.app M).f n

/-- A Grothendieck abelian category admits a functorial termwise monomorphic quasi-isomorphism
from every cochain complex to one whose map in each degree factors through an injective
subobject. -/
theorem exists_functorialInjectiveEnlargement [IsGrothendieckAbelian.{w} C] :
    Nonempty (FunctorialInjectiveEnlargement C) :=
  ⟨{
    functor := injectiveEnlargement C
    inclusion := injectiveEnlargementι C
    mono_f := fun M n => mono_of_mono_fac (enlargementι_f_fst C M n)
    quasiIso := fun M => (enlargementShortComplex_shortExact C M).quasiIso_f_iff.2
      (acyclic_mappingCocone_id _)
    factors_through_injective_subobject := fun M n =>
      ⟨((injectiveEnvelope C).obj M).X n, inferInstance,
        ((injectiveEnvelopeι C).app M).f n,
        (mappingCocone.inl ((injectiveEnvelopeπ C).app M)).v n n (add_zero n),
        mono_of_mono_fac (mappingCocone.inl_v_fst_f ((injectiveEnvelopeπ C).app M) n),
        (enlargementι_f_eq C M n).symm⟩ }⟩

end Statement

end CochainComplex
