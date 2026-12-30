/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EnhancedIndQuotientModels
public import MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualBoundedCohomologySource
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualBoundedLocalizationSource
public import MathlibExt.AlgebraicGeometry.IndSheafInverseImageModels
public import MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageAdditive
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualCompactTensorSource
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualBoundedTensorSource
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualOrdinaryIndSource
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Abelian

/-!
# Additivity and signed totals of the actual Ind tensor

This module proves `actual_tensor_cochain_source`: the prescribed compact-Yoneda Ind tensor is
additive in each variable, and every pair of cochain complexes of ind-sheaves has its native
signed total complex.

The ordinary tensor of sheaves is the sheafification of the pointwise module tensor, so it is
additive in each variable, and so are the compact-generator tensor and its composite with the
Ind Yoneda embedding. The Ind tensor is the pointwise left Kan extension of that generator
bifunctor along the pair of Yoneda embeddings; testing against its colimit cocones and using
the biproduct of a compact generator with itself transports additivity in each variable.
The totals exist because the ind-sheaves have all small coproducts: the compact-support
sheaves have finite coproducts (they are abelian), and the native Ind category has all small
coproducts in that case.

Source: D'Agnolo--Kashiwara, arXiv:1311.2374v2, Sections 2.2 and 3.3 (not read; unverified);
Kashiwara--Schapira, *Ind-sheaves*, Definition 4.2.1 (not read; unverified).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

open _root_.CategoryTheory
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafPushforwardModels
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafInverseImageModels
open MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels
open MathlibExt.AlgebraicGeometry.BorderedRealSpaceModels
open MathlibExt.AlgebraicGeometry.BorderedIndDerivedModels

attribute [local instance] sourceAbelianPreadditive

attribute [local instance] HasDerivedCategory.standard

section Helpers

open _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory

variable {C B H : Type*} [Category C] [Category B] [Category H]
  [Preadditive C] [Preadditive B] [Preadditive H] [HasBinaryBiproducts C]
  (L : C ⥤ B) [L.Additive] (F : C × C ⥤ H) (G : B × B ⥤ H) (α : F ⟶ L.prod L ⋙ G)

/-- The unit of an extension of a bifunctor additive in its first variable: postcomposed with
`G`, it sees the sum of two maps out of a generator in the first variable. -/
private theorem unit_map_add_fst
    (hF : ∀ {c c' : C} (u v : c ⟶ c') (d : C),
      F.map ((u + v, 𝟙 d) : (c, d) ⟶ (c', d)) =
        F.map ((u, 𝟙 d) : (c, d) ⟶ (c', d)) + F.map ((v, 𝟙 d) : (c, d) ⟶ (c', d)))
    (c d : C) {b b' : B} (u v : L.obj c ⟶ b) (w : L.obj d ⟶ b') :
    α.app (c, d) ≫ G.map ((u + v, w) : (L.obj c, L.obj d) ⟶ (b, b')) =
      α.app (c, d) ≫ G.map ((u, w) : (L.obj c, L.obj d) ⟶ (b, b')) +
        α.app (c, d) ≫ G.map ((v, w) : (L.obj c, L.obj d) ⟶ (b, b')) := by
  let w' : L.obj (c ⊞ c) ⟶ b := L.map biprod.fst ≫ u + L.map biprod.snd ≫ v
  have hi : L.map (biprod.inl : c ⟶ c ⊞ c) ≫ w' = u := by
    simp [w', Preadditive.comp_add, ← L.map_comp_assoc]
  have hj : L.map (biprod.inr : c ⟶ c ⊞ c) ≫ w' = v := by
    simp [w', Preadditive.comp_add, ← L.map_comp_assoc]
  have hn (t : c ⟶ c ⊞ c) :
      F.map ((t, 𝟙 d) : (c, d) ⟶ (c ⊞ c, d)) ≫ α.app (c ⊞ c, d) ≫
          G.map ((w', w) : (L.obj (c ⊞ c), L.obj d) ⟶ (b, b')) =
        α.app (c, d) ≫ G.map ((L.map t ≫ w', w) : (L.obj c, L.obj d) ⟶ (b, b')) := by
    rw [← Category.assoc, α.naturality, Category.assoc, Functor.comp_map, ← G.map_comp]
    congr 2
    simp
  calc α.app (c, d) ≫ G.map ((u + v, w) : (L.obj c, L.obj d) ⟶ (b, b'))
      = α.app (c, d) ≫ G.map ((L.map (biprod.inl + biprod.inr) ≫ w', w) :
          (L.obj c, L.obj d) ⟶ (b, b')) := by
        rw [L.map_add, Preadditive.add_comp, hi, hj]
    _ = F.map ((biprod.inl + biprod.inr, 𝟙 d) : (c, d) ⟶ (c ⊞ c, d)) ≫ α.app (c ⊞ c, d) ≫
          G.map ((w', w) : (L.obj (c ⊞ c), L.obj d) ⟶ (b, b')) := (hn _).symm
    _ = _ := by rw [hF, Preadditive.add_comp, hn, hn, hi, hj]

/-- The unit of an extension of a bifunctor additive in its second variable: postcomposed with
`G`, it sees the sum of two maps out of a generator in the second variable. -/
private theorem unit_map_add_snd
    (hF : ∀ (c : C) {d d' : C} (u v : d ⟶ d'),
      F.map ((𝟙 c, u + v) : (c, d) ⟶ (c, d')) =
        F.map ((𝟙 c, u) : (c, d) ⟶ (c, d')) + F.map ((𝟙 c, v) : (c, d) ⟶ (c, d')))
    (c d : C) {b b' : B} (w : L.obj c ⟶ b) (u v : L.obj d ⟶ b') :
    α.app (c, d) ≫ G.map ((w, u + v) : (L.obj c, L.obj d) ⟶ (b, b')) =
      α.app (c, d) ≫ G.map ((w, u) : (L.obj c, L.obj d) ⟶ (b, b')) +
        α.app (c, d) ≫ G.map ((w, v) : (L.obj c, L.obj d) ⟶ (b, b')) := by
  let w' : L.obj (d ⊞ d) ⟶ b' := L.map biprod.fst ≫ u + L.map biprod.snd ≫ v
  have hi : L.map (biprod.inl : d ⟶ d ⊞ d) ≫ w' = u := by
    simp [w', Preadditive.comp_add, ← L.map_comp_assoc]
  have hj : L.map (biprod.inr : d ⟶ d ⊞ d) ≫ w' = v := by
    simp [w', Preadditive.comp_add, ← L.map_comp_assoc]
  have hn (t : d ⟶ d ⊞ d) :
      F.map ((𝟙 c, t) : (c, d) ⟶ (c, d ⊞ d)) ≫ α.app (c, d ⊞ d) ≫
          G.map ((w, w') : (L.obj c, L.obj (d ⊞ d)) ⟶ (b, b')) =
        α.app (c, d) ≫ G.map ((w, L.map t ≫ w') : (L.obj c, L.obj d) ⟶ (b, b')) := by
    rw [← Category.assoc, α.naturality, Category.assoc, Functor.comp_map, ← G.map_comp]
    congr 2
    simp
  calc α.app (c, d) ≫ G.map ((w, u + v) : (L.obj c, L.obj d) ⟶ (b, b'))
      = α.app (c, d) ≫ G.map ((w, L.map (biprod.inl + biprod.inr) ≫ w') :
          (L.obj c, L.obj d) ⟶ (b, b')) := by
        rw [L.map_add, Preadditive.add_comp, hi, hj]
    _ = F.map ((𝟙 c, biprod.inl + biprod.inr) : (c, d) ⟶ (c, d ⊞ d)) ≫ α.app (c, d ⊞ d) ≫
          G.map ((w, w') : (L.obj c, L.obj (d ⊞ d)) ⟶ (b, b')) := (hn _).symm
    _ = _ := by rw [hF, Preadditive.add_comp, hn, hn, hi, hj]

/-- A pointwise left Kan extension of a bifunctor additive in its first variable is additive in
its first variable. -/
private theorem kan_map_add_fst
    (h : (Functor.LeftExtension.mk G α).IsPointwiseLeftKanExtension)
    (hF : ∀ {c c' : C} (u v : c ⟶ c') (d : C),
      F.map ((u + v, 𝟙 d) : (c, d) ⟶ (c', d)) =
        F.map ((u, 𝟙 d) : (c, d) ⟶ (c', d)) + F.map ((v, 𝟙 d) : (c, d) ⟶ (c', d)))
    {A A' : B} (a b : A ⟶ A') (N : B) :
    G.map ((a + b, 𝟙 N) : (A, N) ⟶ (A', N)) =
      G.map ((a, 𝟙 N) : (A, N) ⟶ (A', N)) + G.map ((b, 𝟙 N) : (A, N) ⟶ (A', N)) := by
  apply (h (A, N)).hom_ext'
  rintro ⟨c, d⟩ φ
  change α.app (c, d) ≫ G.map φ ≫ _ = α.app (c, d) ≫ G.map φ ≫ _
  rw [Preadditive.comp_add, Preadditive.comp_add, ← G.map_comp, ← G.map_comp, ← G.map_comp]
  have := unit_map_add_fst L F G α hF c d (φ.1 ≫ a) (φ.1 ≫ b) (φ.2 ≫ 𝟙 N)
  rw [← Preadditive.comp_add] at this
  exact this

/-- A pointwise left Kan extension of a bifunctor additive in its second variable is additive in
its second variable. -/
private theorem kan_map_add_snd
    (h : (Functor.LeftExtension.mk G α).IsPointwiseLeftKanExtension)
    (hF : ∀ (c : C) {d d' : C} (u v : d ⟶ d'),
      F.map ((𝟙 c, u + v) : (c, d) ⟶ (c, d')) =
        F.map ((𝟙 c, u) : (c, d) ⟶ (c, d')) + F.map ((𝟙 c, v) : (c, d) ⟶ (c, d')))
    (N : B) {A A' : B} (a b : A ⟶ A') :
    G.map ((𝟙 N, a + b) : (N, A) ⟶ (N, A')) =
      G.map ((𝟙 N, a) : (N, A) ⟶ (N, A')) + G.map ((𝟙 N, b) : (N, A) ⟶ (N, A')) := by
  apply (h (N, A)).hom_ext'
  rintro ⟨c, d⟩ φ
  change α.app (c, d) ≫ G.map φ ≫ _ = α.app (c, d) ≫ G.map φ ≫ _
  rw [Preadditive.comp_add, Preadditive.comp_add, ← G.map_comp, ← G.map_comp, ← G.map_comp]
  have := unit_map_add_snd L F G α hF c d (φ.1 ≫ 𝟙 N) (φ.2 ≫ a) (φ.2 ≫ b)
  rw [← Preadditive.comp_add] at this
  exact this

end Helpers

section Helpers

open _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory

variable (k : Type) [Field k] (X : TopCat.{0}) [CompactSheafSource k X]
  [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]

private instance indYonedaAdditive : (Ind.yoneda (C := CompactSheaf k X)).Additive :=
  preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance

omit [CompactSheafSource k X] in
/-- The ordinary tensor is additive in its first variable. -/
private theorem ordinaryTensor_map_add_fst {F F' : OrdinarySheaf k X} (u v : F ⟶ F')
    (G : OrdinarySheaf k X) :
    (ordinaryTensor k X).map ((u + v, 𝟙 G) : (F, G) ⟶ (F', G)) =
      (ordinaryTensor k X).map ((u, 𝟙 G) : (F, G) ⟶ (F', G)) +
        (ordinaryTensor k X).map ((v, 𝟙 G) : (F, G) ⟶ (F', G)) := by
  simp only [ordinaryTensor, Functor.comp_map, Functor.prod_map]
  rw [← (presheafToSheaf _ _).map_add]
  congr 1
  ext U : 2
  simp only [tensor_map, NatTrans.app_add, Monoidal.tensorHom_app]
  exact MonoidalPreadditive.add_tensor _ _ _

omit [CompactSheafSource k X] in
/-- The ordinary tensor is additive in its second variable. -/
private theorem ordinaryTensor_map_add_snd (F : OrdinarySheaf k X) {G G' : OrdinarySheaf k X}
    (u v : G ⟶ G') :
    (ordinaryTensor k X).map ((𝟙 F, u + v) : (F, G) ⟶ (F, G')) =
      (ordinaryTensor k X).map ((𝟙 F, u) : (F, G) ⟶ (F, G')) +
        (ordinaryTensor k X).map ((𝟙 F, v) : (F, G) ⟶ (F, G')) := by
  simp only [ordinaryTensor, Functor.comp_map, Functor.prod_map]
  rw [← (presheafToSheaf _ _).map_add]
  congr 1
  ext U : 2
  simp only [tensor_map, NatTrans.app_add, Monoidal.tensorHom_app]
  exact MonoidalPreadditive.tensor_add _ _ _

private theorem tensorGenerators_map_add_fst (S : CompactTensorSource k X)
    {c c' : CompactSheaf k X} (u v : c ⟶ c') (d : CompactSheaf k X) :
    (tensorGenerators k X S).map ((u + v, 𝟙 d) : (c, d) ⟶ (c', d)) =
      (tensorGenerators k X S).map ((u, 𝟙 d) : (c, d) ⟶ (c', d)) +
        (tensorGenerators k X S).map ((v, 𝟙 d) : (c, d) ⟶ (c', d)) := by
  change Ind.yoneda.map _ = Ind.yoneda.map _ + Ind.yoneda.map _
  rw [← Functor.map_add]
  congr 1
  apply ObjectProperty.hom_ext
  exact ordinaryTensor_map_add_fst k X u.hom v.hom d.obj

private theorem tensorGenerators_map_add_snd (S : CompactTensorSource k X)
    (c : CompactSheaf k X) {d d' : CompactSheaf k X} (u v : d ⟶ d') :
    (tensorGenerators k X S).map ((𝟙 c, u + v) : (c, d) ⟶ (c, d')) =
      (tensorGenerators k X S).map ((𝟙 c, u) : (c, d) ⟶ (c, d')) +
        (tensorGenerators k X S).map ((𝟙 c, v) : (c, d) ⟶ (c, d')) := by
  change Ind.yoneda.map _ = Ind.yoneda.map _ + Ind.yoneda.map _
  rw [← Functor.map_add]
  congr 1
  apply ObjectProperty.hom_ext
  exact ordinaryTensor_map_add_snd k X c.obj u.hom v.hom

omit [CompactSheafSource k X] in
/-- The compact-Yoneda tensor extension is pointwise. -/
private theorem hasPointwise (S : CompactTensorSource k X) :
    (compactYonedaPair k X).HasPointwiseLeftKanExtension (tensorGenerators k X S) := by
  rintro ⟨A, B⟩
  let Y : CompactSheaf k X ⥤ IndSheaf k X := Ind.yoneda
  let e (Z : IndSheaf k X) :=
    (CostructuredArrow.post Y (Ind.inclusion (CompactSheaf k X)) Z).asEquivalence.trans
      (CostructuredArrow.mapNatIso Ind.yonedaCompInclusion)
  let lift (Z : IndSheaf k X) := Z.presentation.toCostructuredArrow ⋙ (e Z).inverse
  let hLift (Z : IndSheaf k X) : (lift Z).Final := by
    dsimp only [lift]
    infer_instance
  let q := (CostructuredArrow.prodEquivalence Y Y A B).inverse
  let F := ((lift A).prod (lift B)) ⋙ q
  let hF : F.Final := by
    dsimp only [F, q]
    infer_instance
  change HasColimit (CostructuredArrow.proj (Y.prod Y) (A, B) ⋙ tensorGenerators k X S)
  exact Functor.Final.hasColimit_of_comp F

/-- The actual Ind tensor is a pointwise left Kan extension of the generator tensor. -/
private def isPointwise (S : CompactTensorSource k X) (D : IndTensorSource k X S) :
    (Functor.LeftExtension.mk (indTensor k X S D)
      (tensorGeneratorUnit k X S D)).IsPointwiseLeftKanExtension := by
  have := hasPointwise k X S
  letI := D.hasKan
  have : (indTensor k X S D).IsLeftKanExtension (tensorGeneratorUnit k X S D) := by
    dsimp only [indTensor, tensorGeneratorUnit]
    infer_instance
  exact Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _ _

end Helpers

/-- The prescribed Ind tensor is additive and has its native signed cochain totals. -/
public theorem actual_tensor_cochain_source (k : Type) [Field k] (X : TopCat.{0})
    [CompactSheafSource k X]
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]
    (S : CompactTensorSource k X) (D : IndTensorSource k X S) : TensorCochainSource k X S D
    := by
  let h := isPointwise k X S D
  have hl : (tensorCurried k X S D).Additive := ⟨fun {A A' a b} => by
    ext N
    exact kan_map_add_fst Ind.yoneda (tensorGenerators k X S) (indTensor k X S D)
      (tensorGeneratorUnit k X S D) h (tensorGenerators_map_add_fst k X S) a b N⟩
  have hr (N : IndSheaf k X) : ((tensorCurried k X S D).obj N).Additive := ⟨fun {A A' a b} =>
    kan_map_add_snd Ind.yoneda (tensorGenerators k X S) (indTensor k X S D)
      (tensorGeneratorUnit k X S D) h (tensorGenerators_map_add_snd k X S) N a b⟩
  have ht (K L : CochainComplex (IndSheaf k X) ℤ) :
      HomologicalComplex.HasMapBifunctor K L (tensorCurried k X S D) (.up ℤ) := by
    intro j
    infer_instance
  exact ⟨⟩

end WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests
