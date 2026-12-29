/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Triangulated.HomBijective
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic

/-!
# Iterated cones along pointed endofunctors

Let `T i` be additive endofunctors of an abelian category with natural maps from the identity. To a
complex and a list of indices we attach the complex obtained by replacing, for each index `i` in
turn, the current complex `K` by the cone of `K ⟶ T i K`. If this iterated cone lies in a
triangulated subcategory of the derived category, and that subcategory contains the values of the
functors on the terms that occur, then the original complex lies in it.
-/

public noncomputable section

universe w v u

namespace MathlibExt.CategoryTheory.Triangulated

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.CategoryTheory.Pretriangulated CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} (T : ι → C ⥤ C)
  [∀ i, (T i).Additive] (η : ∀ i, 𝟭 C ⟶ T i)

/-- The map from a complex to its image under the functor `T i`, given by the natural map `η i` in
each degree. -/
def unitMap (i : ι) (K : CochainComplex C ℤ) :
    K ⟶ ((T i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K where
  f n := (η i).app (K.X n)
  comm' m n _ := ((η i).naturality (K.d m n)).symm

@[simp]
theorem unitMap_f (i : ι) (K : CochainComplex C ℤ) (n : ℤ) :
    (unitMap T η i K).f n = (η i).app (K.X n) := by
  rw [unitMap]

/-- The complex obtained from `K` by taking the cones along `η i` for the indices `i` of a list, one
after the other. -/
def iteratedCone : List ι → CochainComplex C ℤ → CochainComplex C ℤ
  | [], K => K
  | i :: l, K => iteratedCone l (mappingCone (unitMap T η i K))

theorem iteratedCone_nil (K : CochainComplex C ℤ) : iteratedCone T η [] K = K := by
  rw [iteratedCone]

theorem iteratedCone_cons (i : ι) (l : List ι) (K : CochainComplex C ℤ) :
    iteratedCone T η (i :: l) K = iteratedCone T η l (mappingCone (unitMap T η i K)) := by
  rw [iteratedCone]

variable [HasDerivedCategory.{w} C]

/-- Let `P` be a triangulated subcategory of the derived category, closed under isomorphisms, and
`G` a class of objects closed under isomorphisms, binary sums and the functors `T i`, whose images
under the functors `T i` lie in `P` when placed in degree zero. A bounded complex with terms in `G`
lies in `P` as soon as one of its iterated cones does. -/
theorem Q_obj_mem_of_iteratedCone (P : ObjectProperty (DerivedCategory C)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (G : ObjectProperty C) [G.IsClosedUnderIsomorphisms]
    (hsum : ∀ A B : C, G A → G B → G (A ⊞ B)) (hT : ∀ (i : ι) (A : C), G A → G ((T i).obj A))
    (hP : ∀ (i : ι) (A : C), G A →
      P ((DerivedCategory.singleFunctor C 0).obj ((T i).obj A)))
    (l : List ι) (K : CochainComplex C ℤ) (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (hK : ∀ n, G (K.X n)) (h : P (DerivedCategory.Q.obj (iteratedCone T η l K))) :
    P (DerivedCategory.Q.obj K) := by
  induction l generalizing K a b with
  | nil => rwa [iteratedCone_nil] at h
  | cons i l ih =>
    rw [iteratedCone_cons] at h
    let φ := unitMap T η i K
    let e (n : ℤ) : (mappingCone φ).X n ≅
        K.X (n + 1) ⊞ (((T i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X n :=
      HomologicalComplex.homotopyCofiber.XIsoBiprod φ n (n + 1) (by simp)
    have hzero (n : ℤ) (h₁ : IsZero (K.X (n + 1))) (h₂ : IsZero (K.X n)) :
        IsZero ((mappingCone φ).X n) :=
      ((biprod_isZero_iff _ _).2 ⟨h₁, (T i).map_isZero h₂⟩).of_iso (e n)
    have : (mappingCone φ).IsStrictlyGE (a - 1) := by
      rw [isStrictlyGE_iff]
      exact fun n hn ↦ hzero n (K.isZero_of_isStrictlyGE a _ (by lia))
        (K.isZero_of_isStrictlyGE a _ (by lia))
    have : (mappingCone φ).IsStrictlyLE b := by
      rw [isStrictlyLE_iff]
      exact fun n hn ↦ hzero n (K.isZero_of_isStrictlyLE b _ (by lia))
        (K.isZero_of_isStrictlyLE b _ (by lia))
    have h₃ : P (DerivedCategory.Q.obj (mappingCone φ)) :=
      ih (mappingCone φ) (a - 1) b
        (fun n ↦ G.prop_of_iso (e n).symm (hsum _ _ (hK _) (hT i _ (hK n)))) h
    have h₂ : P (DerivedCategory.Q.obj
        (((T i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
      Q_obj_mem_of_bounded P _ a b fun n ↦ hP i _ (hK n)
    exact P.ext_of_isTriangulatedClosed₁ _
      (DerivedCategory.mappingCone_triangle_distinguished φ) h₂ h₃

omit [HasDerivedCategory.{w} C]

section Acyclic

variable {D : Type*} [Category* D] [Abelian D]

/-- The image of a mapping cone under an additive functor is acyclic when the functor sends the map
to an isomorphism in each degree. -/
private theorem acyclic_map_mappingCone_of_isIso (E : C ⥤ D) [E.Additive]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (h : ∀ n, IsIso (E.map (φ.f n))) :
    ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj (mappingCone φ)).Acyclic := by
  have h₁ (n : ℤ) : IsIso (((E.mapHomologicalComplex (ComplexShape.up ℤ)).map φ).f n) := h n
  have h₂ : IsIso ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) :=
    HomologicalComplex.Hom.isIso_of_components _
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished
    ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
  have h₄ : IsIso ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
      ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)) := Functor.map_isIso _ _
  have h₃ := (HomotopyCategory.subcategoryAcyclic D).prop_of_isZero
    (Triangle.isZero₃_of_isIso₁ _ hT h₄)
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  exact (HomotopyCategory.subcategoryAcyclic D).prop_of_iso
    ((HomotopyCategory.quotient D _).mapIso (mappingCone.mapHomologicalComplexIso φ E).symm) h₃

/-- The image of a mapping cone under an additive functor is acyclic when the images of the source
and of the target are. -/
private theorem acyclic_map_mappingCone (E : C ⥤ D) [E.Additive] {K L : CochainComplex C ℤ}
    (φ : K ⟶ L) (hK : ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic)
    (hL : ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj L).Acyclic) :
    ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj (mappingCone φ)).Acyclic := by
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished
    ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at hK hL ⊢
  exact (HomotopyCategory.subcategoryAcyclic D).prop_of_iso
    ((HomotopyCategory.quotient D _).mapIso (mappingCone.mapHomologicalComplexIso φ E).symm)
    ((HomotopyCategory.subcategoryAcyclic D).ext_of_isTriangulatedClosed₃ _ hT hK hL)

variable {S : Type*} (E : S → C ⥤ D) [∀ s, (E s).Additive]

/-- Let `E s` be a family of additive functors that is stable, up to isomorphism, under composition
with the functors `T i`. If the images of a complex under all of them are acyclic, then so are the
images of its iterated cones. -/
private theorem acyclic_map_iteratedCone_of_acyclic
    (hE : ∀ (i : ι) (s : S), ∃ t : S, Nonempty (T i ⋙ E s ≅ E t)) (l : List ι)
    (K : CochainComplex C ℤ)
    (hK : ∀ s, (((E s).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic) (s : S) :
    (((E s).mapHomologicalComplex (ComplexShape.up ℤ)).obj (iteratedCone T η l K)).Acyclic := by
  induction l generalizing K with
  | nil => rw [iteratedCone_nil]; exact hK s
  | cons i l ih =>
    rw [iteratedCone_cons]
    refine ih _ fun s ↦ acyclic_map_mappingCone (E s) _ (hK s) ?_
    obtain ⟨t, ⟨e⟩⟩ := hE i s
    exact fun n ↦ (hK t n).of_iso
      ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).app K).symm

/-- Let `E s` be a family of additive functors that is stable, up to isomorphism, under composition
with the functors `T i`. If they all send the natural map `η j` to isomorphisms, for some index `j`
of the list, then they send the iterated cones along that list to acyclic complexes. -/
theorem acyclic_map_iteratedCone
    (hE : ∀ (i : ι) (s : S), ∃ t : S, Nonempty (T i ⋙ E s ≅ E t)) (l : List ι) (j : ι)
    (hj : j ∈ l) (hη : ∀ (s : S) (A : C), IsIso ((E s).map ((η j).app A)))
    (K : CochainComplex C ℤ) (s : S) :
    (((E s).mapHomologicalComplex (ComplexShape.up ℤ)).obj (iteratedCone T η l K)).Acyclic := by
  induction l generalizing K with
  | nil => simp at hj
  | cons i l ih =>
    rw [iteratedCone_cons]
    by_cases hij : j ∈ l
    · exact ih hij _
    · obtain rfl : j = i := (List.mem_cons.1 hj).resolve_right hij
      refine acyclic_map_iteratedCone_of_acyclic T η E hE l _ (fun s ↦ ?_) s
      refine acyclic_map_mappingCone_of_isIso (E s) _ fun n ↦ ?_
      rw [unitMap_f]
      exact hη s _

end Acyclic

end MathlibExt.CategoryTheory.Triangulated
