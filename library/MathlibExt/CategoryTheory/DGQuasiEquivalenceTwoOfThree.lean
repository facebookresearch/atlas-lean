/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModelContracts
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Two out of three for quasi-equivalences of DG categories

A homotopy equivalence in a DG category is a closed degree-zero morphism whose class is an
isomorphism of the degree-zero homotopy category. Composition with a homotopy equivalence, on
either side, is a quasi-isomorphism of Hom complexes.

The quasi-equivalences of small DG categories over a commutative ring satisfy the two-out-of-three
property: if two of `f`, `g` and `f ≫ g` are quasi-equivalences, then so is the third.

## Main definitions

* `IsHomotopyEquiv`: the homotopy equivalences of a DG category.

## Main results

* `quasiIso_iff_elements`: a criterion for quasi-isomorphisms in terms of cocycles.
* `isHomotopyEquiv_iff`: homotopy equivalences in terms of a homotopy inverse.
* `isQuasiEquivalence_comp`, `isQuasiEquivalence_of_comp_right` and
  `isQuasiEquivalence_of_comp_left`: the three cases of two out of three.
* `quasiEquivalences_hasTwoOutOfThreeProperty`: two out of three for the class of
  quasi-equivalences.
-/

@[expose] public section

open CategoryTheory HomologicalComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts

namespace MathlibExt.CategoryTheory.DGFibrations

universe v w w₁ w₂

variable {R : Type v} [CommRing R]

section QuasiIso

private lemma exists_iCycles_eq (K : CochainComplex (ModuleCat.{v} R) ℤ) {b c : ℤ}
    (hbc : b + 1 = c) (z : K.X b) (hz : (K.d b c).hom z = 0) :
    ∃ x : K.cycles b, (K.iCycles b).hom x = z := by
  have h := ShortComplex.exact_of_f_is_kernel (ShortComplex.mk _ _ (K.iCycles_d b c))
    (K.cyclesIsKernel b c ((ComplexShape.up ℤ).next_eq' hbc))
  exact (ShortComplex.moduleCat_exact_iff _).1 h z hz

private lemma exists_toCycles_eq (K : CochainComplex (ModuleCat.{v} R) ℤ) {a b : ℤ}
    (hab : a + 1 = b) (x : K.cycles b) (hx : (K.homologyπ b).hom x = 0) :
    ∃ y : K.X a, (K.toCycles a b).hom y = x := by
  have h := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ a b))
    (K.homologyIsCokernel a b ((ComplexShape.up ℤ).prev_eq' hab))
  exact (ShortComplex.moduleCat_exact_iff _).1 h x hx

private lemma iCycles_injective (K : CochainComplex (ModuleCat.{v} R) ℤ) (b : ℤ) :
    Function.Injective (K.iCycles b).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/- A map `φ : K ⟶ L` of cochain complexes of modules is a quasi-isomorphism if and only if, in
every degree, each cocycle of `L` is the image of a cocycle of `K` up to a coboundary, and each
cocycle of `K` whose image is a coboundary is itself a coboundary. -/
theorem quasiIso_iff_elements {K L : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ L) :
    QuasiIso φ ↔ ∀ a b c : ℤ, a + 1 = b → b + 1 = c →
      (∀ z : L.X b, (L.d b c).hom z = 0 →
        ∃ (x : K.X b) (y : L.X a), (K.d b c).hom x = 0 ∧ (φ.f b).hom x = z + (L.d a b).hom y) ∧
      (∀ (x : K.X b) (y : L.X a), (K.d b c).hom x = 0 → (φ.f b).hom x = (L.d a b).hom y →
        ∃ x' : K.X a, (K.d a b).hom x' = x) := by
  have key (b : ℤ) : QuasiIsoAt φ b ↔ Function.Bijective (homologyMap φ b).hom := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact ConcreteCategory.isIso_iff_bijective (homologyMap φ b)
  have hπ (K : CochainComplex (ModuleCat.{v} R) ℤ) (b : ℤ) :
      Function.Surjective (K.homologyπ b).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hnat (b : ℤ) (x : K.cycles b) : (homologyMap φ b).hom ((K.homologyπ b).hom x) =
      (L.homologyπ b).hom ((cyclesMap φ b).hom x) := by
    simp only [← ModuleCat.comp_apply, homologyπ_naturality]
  have hi (b : ℤ) (x : K.cycles b) : (L.iCycles b).hom ((cyclesMap φ b).hom x) =
      (φ.f b).hom ((K.iCycles b).hom x) := by
    simp only [← ModuleCat.comp_apply, cyclesMap_i]
  have hd (K : CochainComplex (ModuleCat.{v} R) ℤ) (b c : ℤ) (x : K.cycles b) :
      (K.d b c).hom ((K.iCycles b).hom x) = 0 := by
    rw [← ModuleCat.comp_apply, iCycles_d]
    rfl
  have ht (K : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ) (y : K.X a) :
      (K.iCycles b).hom ((K.toCycles a b).hom y) = (K.d a b).hom y := by
    rw [← ModuleCat.comp_apply, toCycles_i]
  have ht' (K : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ) (y : K.X a) :
      (K.homologyπ b).hom ((K.toCycles a b).hom y) = 0 := by
    rw [← ModuleCat.comp_apply, toCycles_comp_homologyπ]
    rfl
  constructor
  · intro hφ a b c hab hbc
    obtain ⟨hinj, hsurj⟩ := (key b).1 (hφ.quasiIsoAt b)
    refine ⟨fun z hz ↦ ?_, fun x y hx hxy ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := exists_iCycles_eq L hbc z hz
      obtain ⟨x, hx⟩ := hsurj ((L.homologyπ b).hom z)
      obtain ⟨x, rfl⟩ := hπ K b x
      rw [hnat, ← sub_eq_zero, ← map_sub] at hx
      obtain ⟨y, hy⟩ := exists_toCycles_eq L hab _ hx
      refine ⟨(K.iCycles b).hom x, y, hd _ _ _ _, ?_⟩
      rw [← ht, hy, map_sub, hi]
      abel
    · obtain ⟨x, rfl⟩ := exists_iCycles_eq K hbc x hx
      have : (K.homologyπ b).hom x = 0 := by
        apply hinj
        have : (cyclesMap φ b).hom x = (L.toCycles a b).hom y := by
          apply iCycles_injective
          rw [hi, ht, hxy]
        rw [hnat, this, ht', map_zero]
      obtain ⟨x', hx'⟩ := exists_toCycles_eq K hab x this
      exact ⟨x', by rw [← ht, hx']⟩
  · intro h
    rw [quasiIso_iff]
    intro b
    obtain ⟨hs, hi'⟩ := h (b - 1) b (b + 1) (by omega) rfl
    rw [key]
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨x, rfl⟩ := hπ K b x
      rw [hnat] at hx
      obtain ⟨y, hy⟩ := exists_toCycles_eq L (a := b - 1) (by omega) _ hx
      obtain ⟨x', hx'⟩ := hi' ((K.iCycles b).hom x) y (hd _ _ _ _) (by rw [← hi, ← hy, ht])
      have : x = (K.toCycles (b - 1) b).hom x' := by
        apply iCycles_injective
        rw [ht, hx']
      rw [this, ht']
    · intro z
      obtain ⟨z, rfl⟩ := hπ L b z
      obtain ⟨x, y, hx, hxy⟩ := hs ((L.iCycles b).hom z) (hd _ _ _ _)
      obtain ⟨x, rfl⟩ := exists_iCycles_eq K rfl x hx
      refine ⟨(K.homologyπ b).hom x, ?_⟩
      have : (cyclesMap φ b).hom x = z + (L.toCycles (b - 1) b).hom y := by
        apply iCycles_injective
        rw [hi, map_add, ht, hxy]
      rw [hnat, this, map_add, ht', add_zero]

end QuasiIso

section HomotopyEquiv

variable {C : Type w} [DGCategory R C]

lemma d_d_apply {x y : C} (i j l : ℤ) (a : DGHom R i x y) :
    ((dgHomComplex R x y).d j l).hom (((dgHomComplex R x y).d i j).hom a) = 0 := by
  rw [← ModuleCat.comp_apply, d_comp_d]
  rfl

lemma homOf_congr {x y : C} {u u' : DGHom R 0 x y} (h : u = u') (hu : u ∈ dgCycles R x y)
    (hu' : u' ∈ dgCycles R x y) :
    DGHomotopyCategory.homOf R u hu = DGHomotopyCategory.homOf R u' hu' := by
  subst h
  rfl

/- A degree-zero morphism of a DG category is a homotopy equivalence when it is closed and its
class is an isomorphism of the degree-zero homotopy category. -/
def IsHomotopyEquiv {x y : C} (u : DGHom R 0 x y) : Prop :=
  ∃ hu : u ∈ dgCycles R x y, IsIso (DGHomotopyCategory.homOf R u hu)

lemma homOf_comp_eq_id_iff {x y : C} {u : DGHom R 0 x y} {v : DGHom R 0 y x}
    (hu : u ∈ dgCycles R x y) (hv : v ∈ dgCycles R y x) :
    DGHomotopyCategory.homOf R u hu ≫ DGHomotopyCategory.homOf R v hv = 𝟙 _ ↔
      ∃ g : DGHom R (-1) x x,
        dgComp R u v (add_zero 0) = dgId R x + ((dgHomComplex R x x).d (-1) 0).hom g := by
  rw [DGHomotopyCategory.homOf_comp, ← DGHomotopyCategory.homOf_dgId,
    DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries]
  refine exists_congr fun g ↦ ?_
  rw [dgCompZero_def, eq_comm, sub_eq_iff_eq_add']
  rfl

/- A degree-zero morphism `u : x ⟶ y` is a homotopy equivalence if and only if it is closed and
there is a closed degree-zero morphism `v : y ⟶ x` such that both composites of `u` and `v`
differ from the identities by coboundaries. -/
theorem isHomotopyEquiv_iff {x y : C} {u : DGHom R 0 x y} :
    IsHomotopyEquiv u ↔ ((dgHomComplex R x y).d 0 1).hom u = 0 ∧
      ∃ v : DGHom R 0 y x, ((dgHomComplex R y x).d 0 1).hom v = 0 ∧
        (∃ g : DGHom R (-1) x x,
          dgComp R u v (add_zero 0) = dgId R x + ((dgHomComplex R x x).d (-1) 0).hom g) ∧
        (∃ g : DGHom R (-1) y y,
          dgComp R v u (add_zero 0) = dgId R y + ((dgHomComplex R y y).d (-1) 0).hom g) := by
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨(mem_dgCycles R).1 hu, ?_⟩
    obtain ⟨v, hv, hv'⟩ := DGHomotopyCategory.exists_homOf_eq R
      (inv (DGHomotopyCategory.homOf R u hu))
    exact ⟨v, (mem_dgCycles R).1 hv,
      (homOf_comp_eq_id_iff hu hv).1 (by rw [hv', IsIso.hom_inv_id]),
      (homOf_comp_eq_id_iff hv hu).1 (by rw [hv', IsIso.inv_hom_id])⟩
  · rintro ⟨hu, v, hv, h₁, h₂⟩
    have hu' : u ∈ dgCycles R x y := (mem_dgCycles R).2 hu
    have hv' : v ∈ dgCycles R y x := (mem_dgCycles R).2 hv
    exact ⟨hu', ⟨DGHomotopyCategory.homOf R v hv', (homOf_comp_eq_id_iff hu' hv').2 h₁,
      (homOf_comp_eq_id_iff hv' hu').2 h₂⟩⟩

lemma isHomotopyEquiv_dgId (x : C) : IsHomotopyEquiv (dgId R x) :=
  ⟨(mem_dgCycles R).2 (dgDifferential_dgId R x), by
    rw [DGHomotopyCategory.homOf_dgId]
    infer_instance⟩

namespace IsHomotopyEquiv

lemma d_eq_zero {x y : C} {u : DGHom R 0 x y} (hu : IsHomotopyEquiv u) (c : ℤ) :
    ((dgHomComplex R x y).d 0 c).hom u = 0 := by
  by_cases hc : 0 + 1 = c
  · subst hc
    exact (mem_dgCycles R).1 hu.1
  · rw [(dgHomComplex R x y).shape _ _ hc]
    rfl

lemma comp {x y z : C} {u : DGHom R 0 x y} {v : DGHom R 0 y z} (hu : IsHomotopyEquiv u)
    (hv : IsHomotopyEquiv v) : IsHomotopyEquiv (dgComp R u v (add_zero 0)) := by
  obtain ⟨hu, _⟩ := hu
  obtain ⟨hv, _⟩ := hv
  rw [← dgCompZero_def]
  exact ⟨dgCompZero_mem_dgCycles R hu hv, by
    rw [← DGHomotopyCategory.homOf_comp R u v hu hv]
    infer_instance⟩

lemma map {D : Type w₁} [DGCategory R D] (F : EnrichedFunctor (Cochains R) C D) {x y : C}
    {u : DGHom R 0 x y} (hu : IsHomotopyEquiv u) : IsHomotopyEquiv (F.dgMap 0 u) := by
  obtain ⟨hu, _⟩ := hu
  refine ⟨F.dgMap_mem_dgCycles hu, ?_⟩
  rw [← F.mapDGHomotopyCategory_map_homOf u hu]
  exact Functor.map_isIso F.mapDGHomotopyCategory _

lemma add_coboundary {x y : C} {t : DGHom R 0 x y} (ht : IsHomotopyEquiv t)
    (w : DGHom R (-1) x y) : IsHomotopyEquiv (t + ((dgHomComplex R x y).d (-1) 0).hom w) := by
  obtain ⟨ht, _⟩ := ht
  have ht' : t + ((dgHomComplex R x y).d (-1) 0).hom w ∈ dgCycles R x y :=
    (mem_dgCycles R).2 ((map_add _ _ _).trans (by
      rw [(mem_dgCycles R).1 ht]
      exact (zero_add _).trans (d_d_apply _ _ _ _)))
  refine ⟨ht', ?_⟩
  have : DGHomotopyCategory.homOf R _ ht' = DGHomotopyCategory.homOf R t ht :=
    (DGHomotopyCategory.homOf_eq_iff R ht' ht).2 ((mem_dgBoundaries R).2 ⟨w, by
      rw [add_sub_cancel_left]
      rfl⟩)
  rw [this]
  infer_instance

lemma of_comp_eq {x y : C} {u : DGHom R 0 x y} (hu : IsHomotopyEquiv u) {v : DGHom R 0 y x}
    (hv : ((dgHomComplex R _ _).d 0 1).hom v = 0) {g : DGHom R (-1) x x}
    (h : dgComp R u v (add_zero 0) = dgId R x + ((dgHomComplex R _ _).d (-1) 0).hom g) :
    IsHomotopyEquiv v := by
  have hv' : v ∈ dgCycles R y x := (mem_dgCycles R).2 hv
  have := hu.2
  refine ⟨hv', ?_⟩
  have : IsIso (DGHomotopyCategory.homOf R u hu.1 ≫ DGHomotopyCategory.homOf R v hv') := by
    rw [(homOf_comp_eq_id_iff hu.1 hv').2 ⟨g, h⟩]
    infer_instance
  exact IsIso.of_isIso_comp_left (DGHomotopyCategory.homOf R u hu.1) _

end IsHomotopyEquiv

lemma exists_isHomotopyEquiv {x y : C}
    (e : DGHomotopyCategory.of R x ≅ DGHomotopyCategory.of R y) :
    ∃ (u : DGHom R 0 x y) (hu : IsHomotopyEquiv u), DGHomotopyCategory.homOf R u hu.1 = e.hom := by
  obtain ⟨u, hu, hu'⟩ := DGHomotopyCategory.exists_homOf_eq R e.hom
  exact ⟨u, ⟨hu, hu' ▸ inferInstance⟩, hu'⟩

private lemma eHomWhiskerRight_dgClosedHomOf_apply {x y : C} {u : DGHom R 0 x y}
    (hu : u ∈ dgCycles R x y) (z : C) (n : ℤ) (a : DGHom R n y z) :
    ((eHomWhiskerRight (Cochains R) (dgClosedHomOf R u hu)
      (ForgetEnrichment.of (Cochains R) z)).f n).hom a = dgComp R u a (zero_add n) := by
  rw [eHomWhiskerRight_f_apply, dgClosedHom_dgClosedHomOf]

private lemma eHomWhiskerLeft_dgClosedHomOf_apply {y z : C} {u : DGHom R 0 y z}
    (hu : u ∈ dgCycles R y z) (x : C) (n : ℤ) (a : DGHom R n x y) :
    ((eHomWhiskerLeft (Cochains R) (ForgetEnrichment.of (Cochains R) x)
      (dgClosedHomOf R u hu)).f n).hom a = dgComp R a u (add_zero n) := by
  rw [eHomWhiskerLeft_f_apply, dgClosedHom_dgClosedHomOf]

namespace IsHomotopyEquiv

/- Let `u : x ⟶ y` be a homotopy equivalence. Every closed morphism from `x` to `z` is, up to a
coboundary, the composite of `u` and a closed morphism from `y` to `z`. -/
lemma exists_dgComp_eq_add {x y z : C} {u : DGHom R 0 x y} (hu : IsHomotopyEquiv u) {a b c : ℤ}
    (hab : a + 1 = b) (hbc : b + 1 = c) (ζ : DGHom R b x z)
    (hζ : ((dgHomComplex R x z).d b c).hom ζ = 0) :
    ∃ (β : DGHom R b y z) (w : DGHom R a x z), ((dgHomComplex R y z).d b c).hom β = 0 ∧
      dgComp R u β (zero_add b) = ζ + ((dgHomComplex R x z).d a b).hom w := by
  obtain ⟨-, v, hv, ⟨g, hg⟩, -⟩ := isHomotopyEquiv_iff.1 hu
  refine ⟨dgComp R v ζ (zero_add b), dgComp R g ζ (by omega : -1 + b = a), ?_, ?_⟩
  · rw [dgHomComplex_d_dgComp R (zero_add 1) hbc hbc, hv, hζ]
    simp
  · rw [← dgComp_assoc R u v ζ (add_zero 0) (zero_add b) (by omega), hg, add_dgComp, dgId_dgComp,
      dgHomComplex_d_dgComp R (by omega : -1 + 1 = (0 : ℤ)) hbc hab g ζ, hζ]
    simp

/- Let `u : x ⟶ y` be a homotopy equivalence. A closed morphism from `y` to `z` whose composite
with `u` is a coboundary is itself a coboundary. -/
lemma exists_d_eq_of_dgComp_eq {x y z : C} {u : DGHom R 0 x y} (hu : IsHomotopyEquiv u)
    {a b c : ℤ} (hab : a + 1 = b) (hbc : b + 1 = c) (β : DGHom R b y z) (w : DGHom R a x z)
    (hβ : ((dgHomComplex R y z).d b c).hom β = 0)
    (hw : dgComp R u β (zero_add b) = ((dgHomComplex R x z).d a b).hom w) :
    ∃ β' : DGHom R a y z, ((dgHomComplex R y z).d a b).hom β' = β := by
  obtain ⟨-, v, hv, -, ⟨g, hg⟩⟩ := isHomotopyEquiv_iff.1 hu
  refine ⟨dgComp R v w (zero_add a) - dgComp R g β (by omega : -1 + b = a), ?_⟩
  rw [map_sub, dgHomComplex_d_dgComp R (zero_add 1) hab hab, hv, ← hw,
    dgHomComplex_d_dgComp R (by omega : -1 + 1 = (0 : ℤ)) hbc hab g β, hβ,
    ← dgComp_assoc R v u β (add_zero 0) (zero_add b) (by omega), hg, add_dgComp, dgId_dgComp]
  simp

/- For a homotopy equivalence `u : x ⟶ y` of a DG category and an object `z`, precomposition with
`u` is a quasi-isomorphism from the Hom complex from `y` to `z` to that from `x` to `z`. -/
theorem quasiIso_eHomWhiskerRight {x y : C} {u : DGHom R 0 x y} (hu : IsHomotopyEquiv u) (z : C) :
    QuasiIso (eHomWhiskerRight (Cochains R) (dgClosedHomOf R u hu.1)
      (ForgetEnrichment.of (Cochains R) z)) := by
  refine (quasiIso_iff_elements _).2 fun a b c hab hbc ↦ ⟨fun ζ hζ ↦ ?_, fun β w hβ hw ↦ ?_⟩
  · obtain ⟨β, w, hβ, h⟩ := hu.exists_dgComp_eq_add hab hbc ζ hζ
    exact ⟨β, w, hβ, (eHomWhiskerRight_dgClosedHomOf_apply hu.1 z b β).trans h⟩
  · exact hu.exists_d_eq_of_dgComp_eq hab hbc β w hβ
      ((eHomWhiskerRight_dgClosedHomOf_apply hu.1 z b β).symm.trans hw)

/- For a homotopy equivalence `u : y ⟶ z` of a DG category and an object `x`, postcomposition with
`u` is a quasi-isomorphism from the Hom complex from `x` to `y` to that from `x` to `z`. -/
theorem quasiIso_eHomWhiskerLeft {y z : C} {u : DGHom R 0 y z} (hu : IsHomotopyEquiv u) (x : C) :
    QuasiIso (eHomWhiskerLeft (Cochains R) (ForgetEnrichment.of (Cochains R) x)
      (dgClosedHomOf R u hu.1)) := by
  obtain ⟨-, v, hv, ⟨g, hg⟩, ⟨g', hg'⟩⟩ := isHomotopyEquiv_iff.1 hu
  refine (quasiIso_iff_elements _).2 fun a b c hab hbc ↦ ?_
  have h₁ (ζ : DGHom R b x z) (hζ : ((dgHomComplex R x z).d b c).hom ζ = 0) :
      ∃ (β : DGHom R b x y) (w : DGHom R a x z), ((dgHomComplex R x y).d b c).hom β = 0 ∧
        dgComp R β u (add_zero b) = ζ + ((dgHomComplex R x z).d a b).hom w := by
    refine ⟨dgComp R ζ v (add_zero b), b.negOnePow • dgComp R ζ g' (by omega : b + -1 = a), ?_, ?_⟩
    · rw [dgHomComplex_d_dgComp R hbc (zero_add 1) hbc, hv, hζ]
      simp
    · rw [dgComp_assoc R ζ v u (add_zero b) (add_zero 0) (by omega), hg', dgComp_add, dgComp_dgId,
        map_zsmul_unit, dgHomComplex_d_dgComp R hbc (by omega : -1 + 1 = (0 : ℤ)) hab ζ g', hζ]
      simp [smul_smul]
  have h₂ (β : DGHom R b x y) (w : DGHom R a x z) (hβ : ((dgHomComplex R x y).d b c).hom β = 0)
      (hw : dgComp R β u (add_zero b) = ((dgHomComplex R x z).d a b).hom w) :
      ∃ β' : DGHom R a x y, ((dgHomComplex R x y).d a b).hom β' = β := by
    refine ⟨dgComp R w v (add_zero a) - b.negOnePow • dgComp R β g (by omega : b + -1 = a), ?_⟩
    rw [map_sub, dgHomComplex_d_dgComp R hab (zero_add 1) hab, hv, ← hw, map_zsmul_unit,
      dgHomComplex_d_dgComp R hbc (by omega : -1 + 1 = (0 : ℤ)) hab β g, hβ,
      dgComp_assoc R β u v (add_zero b) (add_zero 0) (by omega), hg, dgComp_add, dgComp_dgId]
    simp [smul_smul]
  refine ⟨fun ζ hζ ↦ ?_, fun β w hβ hw ↦
    h₂ β w hβ ((eHomWhiskerLeft_dgClosedHomOf_apply hu.1 x b β).symm.trans hw)⟩
  obtain ⟨β, w, hβ, h⟩ := h₁ ζ hζ
  exact ⟨β, w, hβ, (eHomWhiskerLeft_dgClosedHomOf_apply hu.1 x b β).trans h⟩

end IsHomotopyEquiv

end HomotopyEquiv

section TwoOutOfThree

variable {A : Type w} {B : Type w₁} {C : Type w₂} [DGCategory R A] [DGCategory R B]
  [DGCategory R C] {F : EnrichedFunctor (Cochains R) A B} {G : EnrichedFunctor (Cochains R) B C}

private lemma whiskerRight_comp_map {x y : B} {u : DGHom R 0 x y} (hu : IsHomotopyEquiv u)
    (z : B) :
    eHomWhiskerRight (Cochains R) (dgClosedHomOf R u hu.1) (ForgetEnrichment.of (Cochains R) z) ≫
      G.map x z = G.map y z ≫ eHomWhiskerRight (Cochains R) (dgClosedHomOf R _ (hu.map G).1)
        (ForgetEnrichment.of (Cochains R) (G.obj z)) := by
  ext n a
  refine (congrArg ((G.map x z).f n).hom (eHomWhiskerRight_dgClosedHomOf_apply hu.1 z n a)).trans
    (Eq.trans ?_ (eHomWhiskerRight_dgClosedHomOf_apply (hu.map G).1 (G.obj z) n _).symm)
  exact ((G.dgMap_apply _).symm.trans (G.dgMap_dgComp u a (zero_add n))).trans
    (congrArg (fun b ↦ dgComp R (G.dgMap 0 u) b (zero_add n)) (G.dgMap_apply a))

private lemma whiskerLeft_comp_map {y z : B} {u : DGHom R 0 y z} (hu : IsHomotopyEquiv u)
    (x : B) :
    eHomWhiskerLeft (Cochains R) (ForgetEnrichment.of (Cochains R) x) (dgClosedHomOf R u hu.1) ≫
      G.map x z = G.map x y ≫ eHomWhiskerLeft (Cochains R)
        (ForgetEnrichment.of (Cochains R) (G.obj x)) (dgClosedHomOf R _ (hu.map G).1) := by
  ext n a
  refine (congrArg ((G.map x z).f n).hom (eHomWhiskerLeft_dgClosedHomOf_apply hu.1 x n a)).trans
    (Eq.trans ?_ (eHomWhiskerLeft_dgClosedHomOf_apply (hu.map G).1 (G.obj x) n _).symm)
  exact ((G.dgMap_apply _).symm.trans (G.dgMap_dgComp a u (add_zero n))).trans
    (congrArg (fun b ↦ dgComp R b (G.dgMap 0 u) (add_zero n)) (G.dgMap_apply a))

theorem isQuasiEquivalence_iff : F.IsQuasiEquivalence ↔
    (∀ x y : A, QuasiIso (F.map x y)) ∧ ∀ y : B, ∃ x : A,
      Nonempty (DGHomotopyCategory.of R (F.obj x) ≅ DGHomotopyCategory.of R y) := by
  have h : F.IsQuasiFullyFaithful ↔ ∀ x y : A, QuasiIso (F.map x y) := by
    simp only [EnrichedFunctor.isQuasiFullyFaithful_iff_isIso_homologyMap, quasiIso_iff,
      quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨fun hF ↦ ⟨h.1 hF.isQuasiFullyFaithful, hF.essentiallySurjective⟩, fun hF ↦ ?_⟩
  rw [EnrichedFunctor.isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj]
  refine ⟨h.2 hF.1, ⟨fun y ↦ ?_⟩⟩
  obtain ⟨x, ⟨e⟩⟩ := hF.2 (DGHomotopyCategory.underlying R y)
  exact ⟨DGHomotopyCategory.of R x, ⟨e⟩⟩

/- The composite of two quasi-equivalences of DG categories is a quasi-equivalence. -/
theorem isQuasiEquivalence_comp (hF : F.IsQuasiEquivalence) (hG : G.IsQuasiEquivalence) :
    (F.comp (Cochains R) G).IsQuasiEquivalence := by
  rw [isQuasiEquivalence_iff] at hF hG ⊢
  refine ⟨fun x x' ↦ ?_, fun z ↦ ?_⟩
  · have h₁ := hF.1 x x'
    have h₂ := hG.1 (F.obj x) (F.obj x')
    exact quasiIso_comp (F.map x x') (G.map (F.obj x) (F.obj x'))
  · obtain ⟨y, ⟨e⟩⟩ := hG.2 z
    obtain ⟨x, ⟨e'⟩⟩ := hF.2 y
    exact ⟨x, ⟨G.mapDGHomotopyCategory.mapIso e' ≪≫ e⟩⟩

/- For composable DG functors `F` and `G`, if `G` and `F` followed by `G` are quasi-equivalences,
then so is `F`. -/
theorem isQuasiEquivalence_of_comp_right (hG : G.IsQuasiEquivalence)
    (hFG : (F.comp (Cochains R) G).IsQuasiEquivalence) : F.IsQuasiEquivalence := by
  have := hG.isQuasiFullyFaithful.full_mapDGHomotopyCategory
  have := hG.isQuasiFullyFaithful.faithful_mapDGHomotopyCategory
  rw [isQuasiEquivalence_iff] at hG hFG ⊢
  refine ⟨fun x x' ↦ ?_, fun y ↦ ?_⟩
  · have h₁ := hG.1 (F.obj x) (F.obj x')
    have h₂ : QuasiIso (F.map x x' ≫ G.map (F.obj x) (F.obj x')) := hFG.1 x x'
    exact quasiIso_of_comp_right _ (G.map (F.obj x) (F.obj x'))
  · obtain ⟨x, ⟨e⟩⟩ := hFG.2 (G.obj y)
    exact ⟨x, ⟨G.mapDGHomotopyCategory.preimageIso e⟩⟩

/- For composable DG functors `F` and `G`, if `F` and `F` followed by `G` are quasi-equivalences,
then so is `G`. -/
theorem isQuasiEquivalence_of_comp_left (hF : F.IsQuasiEquivalence)
    (hFG : (F.comp (Cochains R) G).IsQuasiEquivalence) : G.IsQuasiEquivalence := by
  rw [isQuasiEquivalence_iff] at hF hFG ⊢
  refine ⟨fun y y' ↦ ?_, fun z ↦ ?_⟩
  · -- Replace `y` and `y'` by isomorphic objects `F x` and `F x'` of the homotopy category.
    obtain ⟨x, ⟨e⟩⟩ := hF.2 y
    obtain ⟨x', ⟨e'⟩⟩ := hF.2 y'
    obtain ⟨s, hs, -⟩ := exists_isHomotopyEquiv e
    obtain ⟨s', hs', -⟩ := exists_isHomotopyEquiv e'
    have h₁ := hF.1 x x'
    have h₂ : QuasiIso (F.map x x' ≫ G.map (F.obj x) (F.obj x')) := hFG.1 x x'
    have h₃ : QuasiIso (G.map (F.obj x) (F.obj x')) := quasiIso_of_comp_left (F.map x x') _
    have h₄ := (congrArg (fun f ↦ QuasiIso f) (whiskerLeft_comp_map (G := G) hs' (F.obj x))).mpr
      (quasiIso_comp _ _ (hφ := h₃)
        (hφ' := (hs'.map G).quasiIso_eHomWhiskerLeft (G.obj (F.obj x))))
    have h₅ : QuasiIso (G.map (F.obj x) y') :=
      quasiIso_of_comp_left _ _ (hφ := hs'.quasiIso_eHomWhiskerLeft (F.obj x)) (hφφ' := h₄)
    have h₆ := (congrArg (fun f ↦ QuasiIso f) (whiskerRight_comp_map (G := G) hs y')).mp
      (quasiIso_comp _ _ (hφ := hs.quasiIso_eHomWhiskerRight y') (hφ' := h₅))
    exact quasiIso_of_comp_right _ _
      (hφ := (hs.map G).quasiIso_eHomWhiskerRight (G.obj y')) (hφφ' := h₆)
  · obtain ⟨x, h⟩ := hFG.2 z
    exact ⟨F.obj x, h⟩

end TwoOutOfThree

/- The quasi-equivalences of small DG categories over a commutative ring satisfy two out of
three. -/
instance quasiEquivalences_hasTwoOutOfThreeProperty (k : Type v) [CommRing k] :
    (quasiEquivalences k).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := isQuasiEquivalence_comp hf hg
  of_postcomp _ _ hg hfg := isQuasiEquivalence_of_comp_right hg hfg
  of_precomp _ _ hf hfg := isQuasiEquivalence_of_comp_left hf hfg

instance quasiEquivalences_containsIdentities (k : Type v) [CommRing k] :
    (quasiEquivalences k).ContainsIdentities where
  id_mem _ := EnrichedFunctor.isQuasiEquivalence_id

end MathlibExt.CategoryTheory.DGFibrations
