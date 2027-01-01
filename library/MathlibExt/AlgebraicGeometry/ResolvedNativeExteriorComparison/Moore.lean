/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedCotangentModels
public import MathlibExt.AlgebraicTopology.ModuleMooreComplex
public import Mathlib.AlgebraicTopology.DoldKan.Normalized

/-!
# Exactness of normalization in nonpositive degrees

For simplicial modules over a commutative ring, normalization extended by zero to positive
cochain degrees preserves levelwise injections, surjections and exact pairs. Use the
natural Moore projector to normalize levelwise lifts.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Moore

open _root_.CategoryTheory _root_.Opposite _root_.AlgebraicTopology
open _root_.AlgebraicTopology.ModuleMooreComplex _root_.AlgebraicTopology.DoldKan
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.CategoryTheory.DGModelContracts
open scoped Simplicial

universe u
variable {k : Type u} [CommRing k] {U V W : SimplicialObject (ModuleCat.{u} k)}

local notation "E" => ComplexShape.embeddingUpIntLE 0

/-- Degree comparison for the extension by zero, via `HomologicalComplex.extendXIso`. -/
def deg (V : SimplicialObject (ModuleCat.{u} k)) (n : ℕ) :
    (normalizeModule V).X (-(n : ℤ)) ≅ ((normalizedMooreComplex (ModuleCat.{u} k)).obj V).X n :=
  ((normalizedMooreComplex (ModuleCat.{u} k)).obj V).extendXIso E (by simp)

/-- The simplicial coefficient in degree `-n`, via the Moore inclusion. -/
def incl (V : SimplicialObject (ModuleCat.{u} k)) (n : ℕ) :
    (normalizeModule V).X (-(n : ℤ)) →ₗ[k] V.obj (op ⦋n⦌) :=
  ((deg V n).hom ≫ (inclusionOfMooreComplexMap V).f n).hom

/-- The Moore projection in degree `-n`, via `PInftyToNormalizedMooreComplex`. -/
def proj (V : SimplicialObject (ModuleCat.{u} k)) (n : ℕ) :
    V.obj (op ⦋n⦌) →ₗ[k] (normalizeModule V).X (-(n : ℤ)) :=
  ((PInftyToNormalizedMooreComplex V).f n ≫ (deg V n).inv).hom

/-- The extended normalized map associated to a simplicial module map. -/
def map (f : U ⟶ V) : normalizeModule U ⟶ normalizeModule V :=
  HomologicalComplex.extendMap ((normalizedMooreComplex (ModuleCat.{u} k)).map f) E

/-- The Moore projection fixes normalized elements, by `splitMonoInclusionOfMooreComplexMap`. -/
theorem proj_incl (n : ℕ) (x : (normalizeModule V).X (-(n : ℤ))) :
    proj V n (incl V n x) = x := by
  have h : (inclusionOfMooreComplexMap V).f n ≫ (PInftyToNormalizedMooreComplex V).f n =
      𝟙 _ := congrArg (fun f => f.f n) (splitMonoInclusionOfMooreComplexMap V).id
  change ((deg V n).hom ≫ (inclusionOfMooreComplexMap V).f n ≫
    (PInftyToNormalizedMooreComplex V).f n ≫ (deg V n).inv).hom x = x
  rw [← Category.assoc _ _ (deg V n).inv, h, Category.id_comp, Iso.hom_inv_id]
  rfl

/-- For a simplicial module over a commutative ring and a natural number `n`, inclusion into
the term of simplicial degree `n` is injective on normalized degree `-n`. -/
theorem incl_injective (V : SimplicialObject (ModuleCat.{u} k)) (n : ℕ) :
    Function.Injective (incl V n) :=
  Function.LeftInverse.injective (proj_incl n)

/-- Normalization has zero terms in positive degrees, by `HomologicalComplex.isZero_extend_X`. -/
theorem pos {i : ℤ} (hi : 0 < i) (x : (normalizeModule V).X i) : x = 0 := by
  have : Subsingleton ((normalizeModule V).X i) := ModuleCat.isZero_iff_subsingleton.mp
    (((normalizedMooreComplex (ModuleCat.{u} k)).obj V).isZero_extend_X E i
      (fun n => by simp; omega))
  exact Subsingleton.elim _ _

private theorem map_f (f : U ⟶ V) (n : ℕ) :
    (map f).f (-(n : ℤ)) =
      (deg U n).hom ≫ ((normalizedMooreComplex (ModuleCat.{u} k)).map f).f n ≫ (deg V n).inv :=
  HomologicalComplex.extendMap_f _ _ (by simp)

/-- Naturality of coefficients, by `ModuleMooreComplex.termEquiv_map_value`. -/
theorem incl_map (f : U ⟶ V) (n : ℕ) (x : (normalizeModule U).X (-(n : ℤ))) :
    incl V n ((map f).f _ x) = f.app (op ⦋n⦌) (incl U n x) := by
  rw [map_f]
  change (((deg U n).hom ≫ ((normalizedMooreComplex (ModuleCat.{u} k)).map f).f n ≫
    (deg V n).inv) ≫ (deg V n).hom ≫ (inclusionOfMooreComplexMap V).f n).hom x = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  exact termEquiv_map_value U f n ((deg U n).hom x)

/-- Naturality of the projection, by `PInftyToNormalizedMooreComplex_naturality`. -/
theorem map_proj (f : U ⟶ V) (n : ℕ) (x : U.obj (op ⦋n⦌)) :
    (map f).f _ (proj U n x) = proj V n (f.app _ x) := by
  have h : (PInftyToNormalizedMooreComplex U).f n ≫
      ((normalizedMooreComplex (ModuleCat.{u} k)).map f).f n =
      f.app (op ⦋n⦌) ≫ (PInftyToNormalizedMooreComplex V).f n :=
    congrArg (fun g => g.f n) (PInftyToNormalizedMooreComplex_naturality f).symm
  rw [map_f]
  change (((PInftyToNormalizedMooreComplex U).f n ≫ (deg U n).inv) ≫
    (deg U n).hom ≫ ((normalizedMooreComplex (ModuleCat.{u} k)).map f).f n ≫
    (deg V n).inv).hom x = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, h]
  rfl

/-- The differential from degree `-(n+1)` is the zeroth face on coefficients,
by `ModuleMooreComplex.termEquiv_d_value`. -/
theorem incl_d (n : ℕ) (x : (normalizeModule V).X (-((n + 1 : ℕ) : ℤ))) :
    incl V n ((normalizeModule V).d _ _ x) = V.δ 0 (incl V (n + 1) x) := by
  have h : (normalizeModule V).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) =
      (deg V (n+1)).hom ≫ ((normalizedMooreComplex (ModuleCat.{u} k)).obj V).d (n+1) n ≫
        (deg V n).inv :=
    HomologicalComplex.extend_d_eq _ _ (by simp) (by simp)
  rw [h]
  change (((deg V (n+1)).hom ≫ ((normalizedMooreComplex (ModuleCat.{u} k)).obj V).d
    (n+1) n ≫ (deg V n).inv) ≫ (deg V n).hom ≫ (inclusionOfMooreComplexMap V).f n).hom x = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  exact termEquiv_d_value V n ((deg V (n+1)).hom x)

/-- A levelwise injective map of simplicial modules over a commutative ring induces an
injection in every normalized degree. -/
theorem map_injective (f : U ⟶ V) (hf : ∀ n, Function.Injective (f.app n)) (i : ℤ) :
    Function.Injective ((map f).f i) := by
  intro x y h
  by_cases hi : 0 < i
  · rw [pos hi x, pos hi y]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
  apply incl_injective U n
  apply hf
  rw [← incl_map, ← incl_map, h]

/-- A levelwise surjective map of simplicial modules over a commutative ring induces a
surjection in every normalized degree by projecting a levelwise lift. -/
theorem map_surjective (f : U ⟶ V) (hf : ∀ n, Function.Surjective (f.app n)) (i : ℤ) :
    Function.Surjective ((map f).f i) := by
  intro y
  by_cases hi : 0 < i
  · exact ⟨0, (map_zero _).trans (pos hi y).symm⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
  obtain ⟨x, hx⟩ := hf _ (incl V n y)
  exact ⟨proj U n x, by rw [map_proj, hx, proj_incl]⟩

/-- A levelwise exact pair of simplicial module maps over a commutative ring is exact in each
extended normalized degree. -/
theorem map_exact (f : U ⟶ V) (g : V ⟶ W)
    (h : ∀ n, Function.Exact (f.app n).hom (g.app n).hom) (i : ℤ) :
    Function.Exact ((map f).f i).hom ((map g).f i).hom := by
  intro y
  by_cases hi : 0 < i
  · exact iff_of_true (pos hi _) ⟨0, (map_zero _).trans (pos hi y).symm⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
  constructor
  · intro hy
    have hz : (g.app _).hom (incl V n y) = 0 := by
      refine (incl_map g n y).symm.trans ?_
      exact (congrArg (incl W n) hy).trans (map_zero _)
    obtain ⟨x, hx⟩ := (h _ _).mp hz
    refine ⟨proj U n x, (map_proj f n x).trans ?_⟩
    exact (congrArg (proj V n) hx).trans (proj_incl n y)
  · rintro ⟨x, rfl⟩
    apply incl_injective W n
    refine (incl_map g n _).trans ?_
    rw [map_zero]
    exact (h _ _).mpr ⟨incl U n x, (incl_map f n x).symm⟩

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Moore
