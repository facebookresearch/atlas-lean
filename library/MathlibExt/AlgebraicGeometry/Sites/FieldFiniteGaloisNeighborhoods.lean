/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Finite Galois refinements of geometric étale neighborhoods

Let k be a commutative ring and Ω a separably closed field of universe u with a k-algebra
structure. The geometric point Spec(Ω) → Spec(k) has a neighborhood category of pointed étale
objects. When k is a field and Ω a prescribed separable closure of k (the original setting, a
special case), each finite Galois intermediate field L⊆Ω gives the neighborhood Spec(L) with its
lift from Spec(Ω); the étale object Spec(L) and the inclusion arrows need only a field extension
Ω/k.

An inclusion L⊆M gives a pointed spectrum arrow Spec(M) → Spec(L), hence a functor from the
subfield poset to the opposite neighborhood category. Every geometric lift to an arbitrary
étale object, without an affine hypothesis on that object, factors through some such finite
Galois neighborhood; this factorization needs only Ω/k Galois.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
universe u
namespace AlgebraicGeometry.Scheme.DerivedSections

attribute [local instance] IsSepClosure.sep_closed

section GeometricPoint

variable (k Ω : Type u) [CommRing k] [Field Ω] [Algebra k Ω] [IsSepClosed Ω]

/-- Let k be a commutative ring and Ω a separably closed field of universe u with a k-algebra
structure. The spectrum map Spec(Ω) → Spec(k) defines fieldGeometricPoint, a point of the small
étale topology of Spec(k). The case of a field k with IsSepClosure k Ω is a special case. -/
def fieldGeometricPoint : (Spec (.of k)).smallEtaleTopology.Point :=
  Scheme.pointSmallEtale (Spec.algebraMap k Ω)

/-- For a commutative ring k and a separably closed k-field Ω (for instance a field k with a
prescribed separable closure Ω), define FieldGeometricNeighborhoods as the category of elements
of the geometric point's fiber functor. Its objects are étale U → Spec(k) with a lift
z : Spec(Ω) → U over k; a morphism carries one lift to the other. -/
abbrev FieldGeometricNeighborhoods := (fieldGeometricPoint k Ω).fiber.Elements

end GeometricPoint

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω]

omit [IsSepClosure k Ω] in
theorem fieldFiniteGalois_algHom_factor [IsGalois k Ω] {A : Type u} [Semiring A] [Algebra k A]
    [Algebra.FiniteType k A] (f : A →ₐ[k] Ω) :
    ∃ (L : FiniteGaloisIntermediateField k Ω) (fL : A →ₐ[k] L),
      (IsScalarTower.toAlgHom k L Ω).comp fL = f := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  let S : Set Ω := f '' (s : Set A)
  have : Finite S := (s.finite_toSet.image f).to_subtype
  let L := FiniteGaloisIntermediateField.adjoin k S
  have hf (a : A) : f a ∈ L.toIntermediateField.toSubalgebra := by
    have ha : a ∈ Algebra.adjoin k (s : Set A) := by rw [hs]; trivial
    have hmap : f a ∈ (Algebra.adjoin k (s : Set A)).map f := ⟨a, ha, rfl⟩
    rw [AlgHom.map_adjoin] at hmap
    exact (Algebra.adjoin_le (S := L.toIntermediateField.toSubalgebra)
      (FiniteGaloisIntermediateField.subset_adjoin k S)) hmap
  refine ⟨L, f.codRestrict L.toIntermediateField.toSubalgebra hf, ?_⟩
  ext a
  rfl

omit [IsSepClosure k Ω] in
/-- Let Ω be a field extension of k and L a finite Galois intermediate field. The morphism
Spec(L) → Spec(k) is an object of the small étale category, denoted fieldFiniteGaloisEtale(k,Ω,L).
A prescribed separable closure Ω of k is a special case. -/
abbrev fieldFiniteGaloisEtale (L : FiniteGaloisIntermediateField k Ω) :
    (Spec (.of k)).Etale := by
  letI : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
  letI : Algebra.FinitePresentation k L :=
    (Algebra.FinitePresentation.of_finiteType (R := k) (A := L)).mp inferInstance
  letI : Algebra.Etale k L := { }
  have h : Etale (Spec.algebraMap k L) := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    exact (RingHom.etale_algebraMap).mpr inferInstance
  exact Scheme.Etale.mk (Spec.algebraMap k L)

/-- For a finite Galois intermediate field L⊆Ω over k, the inclusion L → Ω gives a geometric lift
Spec(Ω) → Spec(L) over Spec(k). This is the fiber point of fieldFiniteGaloisEtale at the
prescribed geometric point. -/
def fieldFiniteGaloisPoint (L : FiniteGaloisIntermediateField k Ω) :
    (fieldGeometricPoint k Ω).fiber.obj (fieldFiniteGaloisEtale k Ω L) :=
  Over.homMk (Spec.algebraMap L Ω)
    ((Spec.homEquivAlgHom (R := k) (A := L) (B := Ω)).symm
      (IsScalarTower.toAlgHom k L Ω)).property

/-- Let Ω be a prescribed separable closure of k and L a finite Galois intermediate field. Pair
the étale object Spec(L) → Spec(k) with its lift Spec(Ω) → Spec(L) to obtain an object of
FieldGeometricNeighborhoods(k,Ω). -/
def fieldFiniteGaloisNeighborhood (L : FiniteGaloisIntermediateField k Ω) :
    FieldGeometricNeighborhoods k Ω :=
  Functor.elementsMk _ (fieldFiniteGaloisEtale k Ω L) (fieldFiniteGaloisPoint k Ω L)

omit [IsSepClosure k Ω] in
/-- For a field extension Ω of k and finite Galois intermediate fields L≤M inside Ω, the field
inclusion L → M induces Spec(M) → Spec(L) over Spec(k). This is the morphism
fieldFiniteGaloisEtale(M) → fieldFiniteGaloisEtale(L), with the direction reversed from the
inclusion. -/
def fieldFiniteGaloisInclusion {L M : FiniteGaloisIntermediateField k Ω} (h : L ≤ M) :
    fieldFiniteGaloisEtale k Ω M ⟶ fieldFiniteGaloisEtale k Ω L :=
  MorphismProperty.Over.homMk
    (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom))
    ((Spec.homEquivAlgHom (R := k) (A := L) (B := M)).symm
      (IntermediateField.inclusion h)).property

theorem fieldFiniteGaloisInclusion_point
    {L M : FiniteGaloisIntermediateField k Ω} (h : L ≤ M) :
    (fieldGeometricPoint k Ω).fiber.map (fieldFiniteGaloisInclusion k Ω h)
        (fieldFiniteGaloisPoint k Ω M) = fieldFiniteGaloisPoint k Ω L := by
  apply Over.OverMorphism.ext
  change Spec.algebraMap M Ω ≫
      Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom) =
    Spec.algebraMap L Ω
  rw [← Spec.map_comp]
  congr 1

/-- Let k,Ω be fields with Ω a prescribed separable closure. The assignment L ↦
op(Spec(L),Spec(Ω)→Spec(L)) defines a functor from FiniteGaloisIntermediateField k Ω to the
opposite geometric-neighborhood category. An inclusion L≤M maps to the opposite of the pointed
spectrum arrow Spec(M) → Spec(L). -/
def fieldFiniteGaloisNeighborhoodFunctor :
    FiniteGaloisIntermediateField k Ω ⥤ (FieldGeometricNeighborhoods k Ω)ᵒᵖ where
  obj L := op (fieldFiniteGaloisNeighborhood k Ω L)
  map f := (Functor.Elements.homMk (fieldFiniteGaloisInclusion k Ω (leOfHom f))
    (fieldFiniteGaloisInclusion_point k Ω (leOfHom f))).op
  map_id L := by
    apply Quiver.Hom.unop_inj
    apply Functor.Elements.hom_ext
    apply MorphismProperty.Over.Hom.ext
    change Spec.map (CommRingCat.ofHom
      (IntermediateField.inclusion (E := L.toIntermediateField)
        (F := L.toIntermediateField) le_rfl).toRingHom) = 𝟙 (Spec (.of L))
    rw [IntermediateField.inclusion_self]
    have e : CommRingCat.ofHom (AlgHom.id k L).toRingHom = 𝟙 (CommRingCat.of L) := by
      ext x; rfl
    exact (congrArg Spec.map e).trans (Spec.map_id _)
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply Functor.Elements.hom_ext
    apply MorphismProperty.Over.Hom.ext
    change Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (leOfHom (f ≫ g))).toRingHom) =
      Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (leOfHom g)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (leOfHom f)).toRingHom)
    rw [← Spec.map_comp]
    congr 1

omit [IsSepClosure k Ω] in
/-- Let Ω be a Galois extension of k, U → Spec(k) an étale object, and z : Spec(Ω) → U a map over
k. There are a finite Galois intermediate field L⊆Ω and r : Spec(L) → U over k such that
Spec(Ω) → Spec(L) →^r U equals z. The target U need not be affine. A prescribed separable
closure Ω of k is a special case. -/
theorem fieldFiniteGalois_refines [IsGalois k Ω]
    (U : (Spec (.of k)).Etale) (z : Spec (.of Ω) ⟶ U.left)
    (hz : z ≫ U.hom = Spec.algebraMap k Ω) :
    ∃ (L : FiniteGaloisIntermediateField k Ω) (r : Spec (.of L) ⟶ U.left),
      r ≫ U.hom = Spec.algebraMap k L ∧ Spec.algebraMap L Ω ≫ r = z := by
  obtain ⟨R, j, _, hj, _⟩ := exists_affine_mem_range_and_range_subset
    (x := z.base default) (U := ⊤) (by simp)
  have hrange : Set.range z.base ⊆ Set.range j.base := by
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default]
  let y := IsOpenImmersion.lift j z hrange
  have hy : y ≫ j = z := IsOpenImmersion.lift_fac j z hrange
  let f := j ≫ U.hom
  let : Algebra k R := (Spec.preimage f).hom.toAlgebra
  have hf : Spec.algebraMap k R = f := Spec.map_preimage f
  have hr : (algebraMap k R).Etale := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    rw [Spec.map_preimage]
    infer_instance
  let : Algebra.Etale k R := (RingHom.etale_algebraMap).mp hr
  let : Module.Finite k R := Algebra.FormallyUnramified.finite_of_free k R
  have hyf : y ≫ Spec.algebraMap k R = Spec.algebraMap k Ω := by
    rw [hf]
    change y ≫ (j ≫ U.hom) = _
    rw [← Category.assoc, hy, hz]
  let μ : R →ₐ[k] Ω := Spec.homEquivAlgHom ⟨y, hyf⟩
  have hμ : Spec.map (CommRingCat.ofHom μ.toRingHom) = y := by
    change Spec.map (Spec.preimage y) = y
    exact Spec.map_preimage y
  obtain ⟨L, μL, hcomp⟩ := fieldFiniteGalois_algHom_factor k Ω μ
  let r0 := Spec.map (CommRingCat.ofHom μL.toRingHom)
  have hry : Spec.algebraMap L Ω ≫ r0 = y := by
    calc
      _ = Spec.map ((CommRingCat.ofHom μL.toRingHom) ≫
          (CommRingCat.ofHom (algebraMap L Ω))) := (Spec.map_comp _ _).symm
      _ = Spec.map (CommRingCat.ofHom μ.toRingHom) := by
        congr 1
        ext a
        exact congrArg (fun t : R →ₐ[k] Ω => t a) hcomp
      _ = y := hμ
  refine ⟨L, r0 ≫ j, ?_, ?_⟩
  · calc
      (r0 ≫ j) ≫ U.hom = r0 ≫ (j ≫ U.hom) := Category.assoc _ _ _
      _ = r0 ≫ Spec.algebraMap k R := congrArg (fun t => r0 ≫ t) hf.symm
      _ = Spec.algebraMap k L :=
        ((Spec.homEquivAlgHom (R := k) (A := R) (B := L)).symm μL).property
  · rw [← Category.assoc, hry, hy]

/-- For an étale object U over Spec(k) and z in the fiber of its prescribed geometric point, there
exist a finite Galois intermediate field L⊆Ω and an étale arrow r : Spec(L) → U whose fiber
map carries the inclusion point of L to z. -/
theorem fieldFiniteGalois_refines_point
    (U : (Spec (.of k)).Etale) (z : (fieldGeometricPoint k Ω).fiber.obj U) :
    ∃ (L : FiniteGaloisIntermediateField k Ω)
      (r : fieldFiniteGaloisEtale k Ω L ⟶ U),
      (fieldGeometricPoint k Ω).fiber.map r (fieldFiniteGaloisPoint k Ω L) = z := by
  obtain ⟨L, r, hr, hz⟩ := fieldFiniteGalois_refines k Ω U z.left (Over.w z)
  let r' : fieldFiniteGaloisEtale k Ω L ⟶ U := MorphismProperty.Over.homMk r hr
  refine ⟨L, r', ?_⟩
  apply Over.OverMorphism.ext
  exact hz

/-- Let Ω be a prescribed separable closure of k and d an object of the opposite
geometric-neighborhood category. There exists a finite Galois intermediate field L⊆Ω with a
morphism d → fieldFiniteGaloisNeighborhoodFunctor(L). This states existence of a finite Galois
refinement in the colimit indexing direction. -/
theorem fieldFiniteGaloisNeighborhoodFunctor_refines
    (d : (FieldGeometricNeighborhoods k Ω)ᵒᵖ) :
    ∃ L, Nonempty (d ⟶ (fieldFiniteGaloisNeighborhoodFunctor k Ω).obj L) := by
  obtain ⟨L, r, hr⟩ := fieldFiniteGalois_refines_point k Ω d.unop.obj d.unop.val
  exact ⟨L, ⟨(Functor.Elements.homMk r hr).op⟩⟩

/-- For a field k and prescribed separable closure Ω, the finite Galois neighborhood functor takes
L to the opposite pointed spectrum of L and inclusions to the corresponding spectrum maps. It
preserves identities and composition. Every map Spec(Ω) → U over k with U étale factors
through Spec(L) for a finite Galois subfield L⊆Ω, and every opposite geometric neighborhood
has an arrow to the functor's value at such an L. -/
theorem original_field_finite_galois_pointed_neighborhoods :
    (∀ L, (fieldFiniteGaloisNeighborhoodFunctor k Ω).obj L =
      op (fieldFiniteGaloisNeighborhood k Ω L)) ∧
    (∀ {L M} (f : L ⟶ M),
      ((fieldFiniteGaloisNeighborhoodFunctor k Ω).map f).unop.hom.left =
        Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (leOfHom f)).toRingHom)) ∧
    (∀ L, (fieldFiniteGaloisNeighborhoodFunctor k Ω).map (𝟙 L) =
      𝟙 ((fieldFiniteGaloisNeighborhoodFunctor k Ω).obj L)) ∧
    (∀ {L M N} (f : L ⟶ M) (g : M ⟶ N),
      (fieldFiniteGaloisNeighborhoodFunctor k Ω).map (f ≫ g) =
        (fieldFiniteGaloisNeighborhoodFunctor k Ω).map f ≫
          (fieldFiniteGaloisNeighborhoodFunctor k Ω).map g) ∧
    (∀ (U : (Spec (.of k)).Etale) (z : Spec (.of Ω) ⟶ U.left)
      (_hz : z ≫ U.hom = Spec.algebraMap k Ω),
      ∃ (L : FiniteGaloisIntermediateField k Ω) (r : Spec (.of L) ⟶ U.left),
        r ≫ U.hom = Spec.algebraMap k L ∧ Spec.algebraMap L Ω ≫ r = z) ∧
    ∀ d : (FieldGeometricNeighborhoods k Ω)ᵒᵖ,
      ∃ L, Nonempty (d ⟶ (fieldFiniteGaloisNeighborhoodFunctor k Ω).obj L) := by
  exact ⟨fun _ => rfl, fun _ => rfl,
    (fieldFiniteGaloisNeighborhoodFunctor k Ω).map_id,
    (fieldFiniteGaloisNeighborhoodFunctor k Ω).map_comp,
    fieldFiniteGalois_refines k Ω, fieldFiniteGaloisNeighborhoodFunctor_refines k Ω⟩

end AlgebraicGeometry.Scheme.DerivedSections
