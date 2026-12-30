/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution

/-!
# Smallness of bounded objects in a derived category

In the derived category of a Grothendieck abelian category, bounded objects whose
cohomology objects belong to an essentially small class form an essentially small class.
The bounds need not be uniform.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

universe w v u

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory A]

private theorem smallHom [IsGrothendieckAbelian.{w} A] : LocallySmall.{w} (DerivedCategory A) := by
  constructor
  intro X Y
  let K := Q.objPreimage X
  obtain ⟨I, f, hi, hf⟩ := CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian.{w}
    A (Q.objPreimage Y)
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  have : Small.{w} (K ⟶ I) := small_of_injective
    (f := fun a : K ⟶ I => a.f) (fun _ _ h => HomologicalComplex.Hom.ext h)
  have : Small.{w} (q.obj K ⟶ q.obj I) := small_of_surjective (q.map_surjective (X := K) (Y := I))
  let e := (quotientCompQhIso A).app K ≪≫ Q.objObjPreimageIso X
  let e' := (quotientCompQhIso A).app I ≪≫ (asIso (Q.map f)).symm ≪≫ Q.objObjPreimageIso Y
  exact small_of_surjective ((e.homCongr e').surjective.comp
    (CochainComplex.IsKInjective.Qh_map_bijective (q.obj K) I).surjective)

private theorem smallExtension [LocallySmall.{w} (DerivedCategory A)]
    (P Q : ObjectProperty (DerivedCategory A)) [ObjectProperty.EssentiallySmall.{w} P]
    [ObjectProperty.EssentiallySmall.{w} Q] :
    ObjectProperty.EssentiallySmall.{w} (P.extensionProduct Q) := by
  obtain ⟨P', hp, _, hp'⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{w} P
  obtain ⟨Q', hq, _, hq'⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{w} Q
  let I := Σ x : Subtype P', Σ y : Subtype Q', y.val ⟶ x.val⟦(1 : ℤ)⟧
  have h (i : I) := distinguished_cocone_triangle₂ i.2.2
  choose mid a b hmid using h
  refine ObjectProperty.EssentiallySmall.of_le (Q := (ObjectProperty.ofObj mid).isoClosure) ?_
  rintro M ⟨X, Y, f, g, d, hd, hx, hy⟩
  obtain ⟨X', hx', ⟨e⟩⟩ := hp' X hx
  obtain ⟨Y', hy', ⟨e'⟩⟩ := hq' Y hy
  let i : I := ⟨⟨X', hx'⟩, ⟨Y', hy'⟩, e'.inv ≫ d ≫ e.hom⟦(1 : ℤ)⟧'⟩
  refine ⟨mid i, ⟨i⟩, ⟨Triangle.π₂.mapIso (isoTriangleOfIso₁₃ _ _ hd (hmid i) e e' ?_)⟩⟩
  exact (e'.hom_inv_id_assoc _).symm

open HomologySequence

private theorem lowIso (T : Triangle (DerivedCategory A)) (ht : T ∈ distTriang _)
    (n : ℤ) [T.obj₃.IsGE n] (i : ℤ) (hi : i < n) : IsIso ((homologyFunctor A i).map T.mor₁) := by
  have : Mono ((homologyFunctor A i).map T.mor₁) :=
    (mono_homologyMap_mor₁_iff T ht (i-1) i).2 <|
      (isZero_of_isGE _ n (i-1) (by omega)).eq_of_src _ _
  have : Epi ((homologyFunctor A i).map T.mor₁) :=
    (epi_homologyMap_mor₁_iff T ht i).2 <| (isZero_of_isGE _ n i hi).eq_of_tgt _ _
  exact isIso_of_mono_of_epi _

private theorem highIso (T : Triangle (DerivedCategory A)) (ht : T ∈ distTriang _)
    (n : ℤ) [T.obj₁.IsLE n] (i : ℤ) (hi : n < i) : IsIso ((homologyFunctor A i).map T.mor₂) := by
  have : Mono ((homologyFunctor A i).map T.mor₂) :=
    (mono_homologyMap_mor₂_iff T ht i).2 <| (isZero_of_isLE _ n i hi).eq_of_src _ _
  have : Epi ((homologyFunctor A i).map T.mor₂) :=
    (epi_homologyMap_mor₂_iff T ht i (i+1)).2 <|
      (isZero_of_isLE _ n (i+1) (by omega)).eq_of_tgt _ _
  exact isIso_of_mono_of_epi _

private def interval (P : ObjectProperty A) (a b : ℤ) : ObjectProperty (DerivedCategory A) :=
  fun X => X.IsGE a ∧ X.IsLE b ∧ ∀ i : ℤ, a ≤ i → i ≤ b → P ((homologyFunctor A i).obj X)

private theorem single_le (P : ObjectProperty A) (a : ℤ) :
    interval P a a ≤ P.map (singleFunctor A a) := by
  rintro X ⟨ha, hb, h⟩
  obtain ⟨Y, ⟨e⟩⟩ := X.exists_iso_singleFunctor_obj_of_isGE_of_isLE a
  let i := (homologyFunctor A a).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso A a).app Y
  exact ⟨_, h a le_rfl le_rfl, ⟨(singleFunctor A a).mapIso i ≪≫ e.symm⟩⟩

private theorem interval_succ (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms]
    (a b : ℤ) (hab : a ≤ b + 1) : interval P a (b + 1) ≤
      (interval P a b).extensionProduct (interval P (b + 1) (b + 1)) := by
  rintro X ⟨ha, hb, h⟩
  obtain ⟨L, H, hl, hh, f, g, d, hd⟩ := TStructure.t.exists_triangle X b (b + 1) rfl
  have hl' : L.IsLE b := ⟨hl⟩
  have hh' : H.IsGE (b + 1) := ⟨hh⟩
  have : (Triangle.mk f g d).obj₃.IsGE (b + 1) := hh'
  have : (Triangle.mk f g d).obj₁.IsLE b := hl'
  have lo (i : ℤ) (hi : i ≤ b) : IsIso ((homologyFunctor A i).map f) :=
    lowIso _ hd (b + 1) i (by omega)
  have hi (i : ℤ) (hi : b < i) : IsIso ((homologyFunctor A i).map g) := highIso _ hd b i hi
  refine ⟨L, H, f, g, d, hd, ⟨?_, hl', ?_⟩, hh', ?_, ?_⟩
  · rw [isGE_iff]
    intro i hi
    by_cases hle : i ≤ b
    · have := lo i hle
      exact (isZero_of_isGE X a i hi).of_iso (asIso ((homologyFunctor A i).map f))
    · exact isZero_of_isLE L b i (by omega)
  · intro i hai hib
    have := lo i hib
    exact P.prop_of_iso (asIso ((homologyFunctor A i).map f)).symm (h i hai (by omega))
  · rw [isLE_iff]
    intro i hbi
    have := hi i (by omega)
    exact (isZero_of_isLE X (b + 1) i hbi).of_iso (asIso ((homologyFunctor A i).map g)).symm
  · intro i hbi hib
    have := hi i (by omega)
    exact P.prop_of_iso (asIso ((homologyFunctor A i).map g)) (h i (by omega) hib)

/-- In a Grothendieck abelian category relative to a universe `w`, the bounded derived
objects all of whose cohomology objects satisfy an isomorphism-closed, `w`-essentially small
property `P` form a `w`-essentially small class. -/
public theorem essentiallySmall_bounded_homology [IsGrothendieckAbelian.{w} A]
    (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms] [ObjectProperty.EssentiallySmall.{w} P] :
    ObjectProperty.EssentiallySmall.{w} (fun X : DerivedCategory A =>
      ∃ a b : ℤ, X.IsGE a ∧ X.IsLE b ∧ ∀ i, P ((homologyFunctor A i).obj X)) := by
  have := smallHom.{w} (A := A)
  have hs (a : ℤ) := ObjectProperty.EssentiallySmall.of_le.{w} (single_le P a)
  have h (a : ℤ) (n : ℕ) : ObjectProperty.EssentiallySmall.{w} (interval P a (a + n)) := by
    induction n with
    | zero => simpa using hs a
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      have := hs (a + n + 1)
      have := smallExtension.{w} (interval P a (a + n)) (interval P (a + n + 1) (a + n + 1))
      exact ObjectProperty.EssentiallySmall.of_le (interval_succ P a (a + n) (by omega))
  refine ObjectProperty.EssentiallySmall.of_le
    (Q := ⨆ (a : ℤ) (n : ℕ), interval P a (a + n)) ?_
  rintro X ⟨a, b, ha, hb, hp⟩
  refine (le_iSup (fun a : ℤ => ⨆ n : ℕ, interval P a (a + n)) a) X ?_
  refine (le_iSup (fun n : ℕ => interval P a (a + n)) (b - a).toNat) X ?_
  exact ⟨ha, (isLE_iff _ _).mpr fun i hi => isZero_of_isLE X b i (by omega), fun i _ _ => hp i⟩

end DerivedCategory
