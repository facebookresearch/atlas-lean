/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.BarComparison
public import MathlibExt.Algebra.Homology.ProjectiveComparison

/-!
# Comparing the bar model with local projective resolutions

On a scheme over a field, a complex of modules resolving the direct
image of the unit need not consist of projectives. If it vanishes
above a fixed degree, the bar resolution over the field has K-projective
stalks. This allows the comparison with a
zero-differential target after pullback to be checked using different
K-projective replacements at different stalks.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

open CategoryTheory BarTotal _root_.AlgebraicGeometry Scheme.Modules FourierMukai

attribute [local instance] HasDerivedCategory.standard

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
  (i : X ⟶ Y)

/-- On a scheme over a field `k`, the bar resolution over `k` of a
complex of modules vanishing above `n` has K-projective stalks,
by `CochainComplex.isKProjective_of_projective`,
`bar_isStrictlyLE`, and `projective_freeLayer_stalk`. -/
theorem isKProjective_bar (P : Cochains Y) (n : ℤ) [P.IsStrictlyLE n] (y : Y) :
    CochainComplex.IsKProjective ((stalk y).mapHomologicalComplex _ |>.obj (barComplex p P)) := by
  have h (j : ℤ) : Projective
      (((stalk y).mapHomologicalComplex _ |>.obj (barComplex p P)).X j) :=
    projective_freeLayer_stalk p y (total (freeLayer p) P j)
  have : CochainComplex.IsStrictlyLE
      ((stalk y).mapHomologicalComplex _ |>.obj (barComplex p P)) n := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro j hj
    exact (stalk y).map_isZero ((CochainComplex.isStrictlyLE_iff _ _).mp
      (bar_isStrictlyLE p P n) j hj)
  exact CochainComplex.isKProjective_of_projective _ n

/-- Compatibility of a graded map with a stalkwise K-projective replacement:
at `x` there is a quasi-isomorphism from a K-projective complex to the
stalk of `P`, whose composite with the graded map becomes invertible
in every degree after extension of scalars to the source stalk. -/
def StalkComparison (P W : Cochains Y) (π : ∀ j, P.X j ⟶ W.X j) (x : X) : Prop :=
  ∃ (K : CochainComplex (ModuleCat.{u} (Y.presheaf.stalk (i x))) ℤ)
    (b : K ⟶ ((stalk (i x)).mapHomologicalComplex _).obj P),
      K.IsKProjective ∧ QuasiIso b ∧ ∀ j,
        IsIso ((ModuleCat.extendScalars (i.stalkMap x).hom).map
          (b.f j ≫ (stalk (i x)).map (π j)))

variable {P W : Cochains Y} (π : ∀ j, P.X j ⟶ W.X j)
  (q : ((pullback i).mapHomologicalComplex _).obj P ⟶
    ((pullback i).mapHomologicalComplex _).obj W)

private lemma quasiIso_at_point (n : ℤ) [P.IsStrictlyLE n]
    (hq : ∀ j, q.f j = (pullback i).map (π j))
    (x : X) (hx : StalkComparison i P W π x) :
    QuasiIso (((stalk x).mapHomologicalComplex _).map
      (((pullback i).mapHomologicalComplex _).map
        (augmentation P (G := freeLayer p) (structureAdjunction p).counit) ≫ q)) := by
  obtain ⟨K, b, hK, hb, he⟩ := hx
  let H := ModuleCat.extendScalars.{u,u,u} (i.stalkMap x).hom
  have : H.Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ (by
      rw [ObjectProperty.preservesFiniteColimits_iff]
      infer_instance)
  let L := (stalk (i x)).mapHomologicalComplex (ComplexShape.up ℤ)
  let F := H.mapHomologicalComplex (ComplexShape.up ℤ)
  let G := (pullback i ⋙ stalk x).mapHomologicalComplex (ComplexShape.up ℤ)
  let A := augmentation P (G := freeLayer p) (structureAdjunction p).counit
  let E : G ≅ L ⋙ F := NatIso.mapHomologicalComplex (pullbackStalk x i) _
  let r := ((stalk x).mapHomologicalComplex _).map q
  let t := E.inv.app P ≫ r ≫ E.hom.app W
  have ht (j : ℤ) : t.f j = H.map ((stalk (i x)).map (π j)) := by
    change (pullbackStalk x i).inv.app (P.X j) ≫ (stalk x).map (q.f j) ≫
      (pullbackStalk x i).hom.app (W.X j) = _
    rw [hq]
    rw [← CategoryTheory.Functor.comp_map, ← (pullbackStalk x i).inv.naturality_assoc,
      Iso.inv_hom_id_app, Category.comp_id]
    rfl
  have ha : QuasiIso (L.map A) := by
    have := quasiIso_bar p P
    unfold L A
    infer_instance
  have := isKProjective_bar p P n (i x)
  have hi (j : ℤ) : IsIso ((F.map b ≫ t).f j) := by
    change IsIso (H.map (b.f j) ≫ t.f j)
    rw [ht, ← H.map_comp]
    exact he j
  have := HomologicalComplex.Hom.isIso_of_components (F.map b ≫ t)
  have h := CochainComplex.IsKProjective.quasiIso_map_comp (L.map A) b H t inferInstance
  rw [CategoryTheory.Functor.map_comp]
  change QuasiIso (G.map A ≫ r)
  rw [← quasiIso_iff_comp_right _ (E.hom.app W), Category.assoc,
    ← quasiIso_iff_comp_left (E.inv.app (barComplex p P)) _, ← E.inv.naturality_assoc]
  exact h

/-- Vanishing of a map between module sheaves can be checked on stalks,
by `TopCat.Presheaf.section_ext`. -/
theorem eq_zero_of_stalk {M N : X.Modules} (g : M ⟶ N)
    (h : ∀ x : X, (stalk x).map g = 0) : g = 0 := by
  apply (toPresheaf X).map_injective
  ext U s
  apply TopCat.Presheaf.section_ext (⟨_, N.isSheaf⟩ : TopCat.Sheaf Ab.{u} X) U
  intro x hx
  have e : (stalk x).map g = (stalk x).map (0 : M ⟶ N) := by rw [h, Functor.map_zero]
  exact (SheafOfModules.moduleStalk_map_germ X.sheaf x (M := M) (N := N)
    g U hx s).symm.trans ((ConcreteCategory.congr_hom e _).trans
      (SheafOfModules.moduleStalk_map_germ X.sheaf x (M := M) (N := N) (0 : M ⟶ N) U hx s))

/-- Pullback kills a morphism if extension of scalars kills its map of
stalks at every source point. Use naturality of `pullbackStalk`. -/
theorem pullback_map_zero {M N : Y.Modules} (g : M ⟶ N)
    (h : ∀ x : X, (ModuleCat.extendScalars (i.stalkMap x).hom).map
      ((stalk (i x)).map g) = 0) : (pullback i).map g = 0 := by
  apply eq_zero_of_stalk
  intro x
  rw [← cancel_mono ((pullbackStalk x i).hom.app N), ← Functor.comp_map,
    (pullbackStalk x i).hom.naturality, Functor.comp_map, h, Limits.comp_zero, Limits.zero_comp]

include p in
/-- Suppose a closed immersion into a scheme over a field admits the
following data, and derived pullbacks and pushforwards exist. Let `P`
vanish above `n` and resolve the direct image of the unit. Suppose its
differentials vanish after extension to each source stalk. If a graded
map to a zero-differential complex satisfies `StalkComparison` at every
source point, the derived self-intersection is formal. -/
theorem isFormal_of_stalkComparison [IsClosedImmersion i] [HasDerivedPullbacks.{u}]
    [HasDerivedPushforwards.{u}] (n : ℤ) [P.IsStrictlyLE n]
    (a : P ⟶ directUnit i) [QuasiIso a]
    (hP : ∀ j x, (ModuleCat.extendScalars (i.stalkMap x).hom).map
      ((stalk (i x)).map (P.d j (j + 1))) = 0)
    (hW : ∀ j l, W.d j l = 0)
    (h : ∀ x, StalkComparison i P W π x) : IsFormal (selfIntersection i) := by
  let G := (pullback i).mapHomologicalComplex (ComplexShape.up ℤ)
  have hd (j l : ℤ) : (G.obj W).d j l = 0 := by
    change (pullback i).map (W.d j l) = _
    rw [hW, Functor.map_zero]
  let q : G.obj P ⟶ G.obj W := CochainComplex.ofHom (fun j => (pullback i).map (π j))
    (fun j => by
      rw [hd, Limits.comp_zero]
      change _ = (pullback i).map (P.d j (j + 1)) ≫ _
      rw [pullback_map_zero i _ (hP j), Limits.zero_comp])
  let r := G.map (augmentation P (G := freeLayer p) (structureAdjunction p).counit) ≫ q
  have : QuasiIso r :=
    quasiIso_of_stalk r fun x => quasiIso_at_point p i π q n (fun _ => rfl) x (h x)
  have : IsIso (DerivedCategory.Q.map r) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules r).mpr ‹QuasiIso r›
  exact isFormal_of_zero_differential _ (G.obj W)
    (selfIntersectionIsoBar p i P a ≪≫ @asIso _ _ _ _ (DerivedCategory.Q.map r) this) hd

end MathlibExt.AlgebraicGeometry.DerivedSelfIntersections
