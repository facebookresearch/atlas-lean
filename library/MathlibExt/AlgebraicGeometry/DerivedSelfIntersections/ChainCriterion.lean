/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.StalkCriterion
public import MathlibExt.Algebra.Homology.Embedding.MapExtend

/-!
# A chain complex criterion for formality

For a closed immersion, work with resolutions of the direct image
of the unit in nonnegative chain degrees. Extend by zero to
cochain complexes, placing degree `n` in degree `-n`. The comparison
to local projective resolutions passes through this extension by the
compatibility of the stalk functor with extension by zero.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

open CategoryTheory Limits _root_.AlgebraicGeometry Scheme.Modules FourierMukai
open HomologicalComplex ComplexShape

universe u

variable {X Y : Scheme.{u}} (i : X ⟶ Y) (P W : ChainComplex Y.Modules ℕ)
  (π : ∀ n, P.X n ⟶ W.X n)

local notation "e" => embeddingDownNat

/-- For a scheme morphism `i : X ⟶ Y` and `x : X`, there exist a termwise projective chain
complex `K` over the stalk ring at `i x` and a quasi-isomorphism `b` from `K` to the stalk
complex of `P` there, such that in every degree the composite of `b` with the stalk of `π`
becomes an isomorphism after extending scalars along the stalk map of `i` at `x`. -/
def ChainStalkComparison (x : X) : Prop :=
  ∃ (K : ChainComplex (ModuleCat.{u} (Y.presheaf.stalk (i x))) ℕ)
    (b : K ⟶ ((stalk (i x)).mapHomologicalComplex _).obj P),
      (∀ n, Projective (K.X n)) ∧ QuasiIso b ∧ ∀ n,
        IsIso ((ModuleCat.extendScalars (i.stalkMap x).hom).map
          (b.f n ≫ (stalk (i x)).map (π n)))

variable {P W}

/-- For natural-number chain complexes `P` and `W` of modules on a scheme and a graded family
`π` from `P` to `W`, there exists a family of morphisms between the terms of their extensions
by zero to integer cochain degrees. In degree `embeddingDownNat.f n` it agrees with `π n` under
the canonical identifications. No compatibility with the differentials is required. -/
theorem exists_extend_graded (P W : ChainComplex Y.Modules ℕ) (π : ∀ n, P.X n ⟶ W.X n) :
    ∃ q : ∀ j, (P.extend e).X j ⟶ (W.extend e).X j,
      ∀ n j (h : embeddingDownNat.f n = j),
        q j = (P.extendXIso e h).hom ≫ π n ≫ (W.extendXIso e h).inv := by
  suffices ∀ j, ∃ g : (P.extend e).X j ⟶ (W.extend e).X j,
      ∀ n (h : embeddingDownNat.f n = j),
        g = (P.extendXIso e h).hom ≫ π n ≫ (W.extendXIso e h).inv by
    choose q h using this
    exact ⟨q, fun n j => h j n⟩
  intro j
  by_cases h : ∃ n, embeddingDownNat.f n = j
  · obtain ⟨n, rfl⟩ := h
    refine ⟨(P.extendXIso e (i := n) rfl).hom ≫ π n ≫ (W.extendXIso e rfl).inv, ?_⟩
    intro m hm
    have : m = n := by simpa using hm
    subst m
    rfl
  · exact ⟨0, fun n hn => (h ⟨n, hn⟩).elim⟩

private lemma isIso_extend_component {C D E : Type*} [Category* C] [Category* D]
    [Category* E] [HasZeroMorphisms C] [HasZeroObject C]
    [HasZeroMorphisms D] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (H : D ⥤ E)
    {K : ChainComplex D ℕ} (U V : ChainComplex C ℕ)
    (b : K ⟶ (F.mapHomologicalComplex _).obj U)
    (n : ℕ) (j : ℤ) (hn : embeddingDownNat.f n = j)
    (p : U.X n ⟶ V.X n) (hi : IsIso (H.map (b.f n ≫ F.map p))) :
    IsIso (H.map (((extendMap b e).f j ≫
      ((F.mapHomologicalComplexExtendIso e).hom.app U).f j) ≫
      F.map ((U.extendXIso e hn).hom ≫ p ≫ (V.extendXIso e hn).inv))) := by
  have ht := F.mapHomologicalComplexExtendIso_hom_app_f e U n j hn
  erw [extendMap_f b e hn, F.map_comp, F.map_comp]
  erw [Category.assoc, Category.assoc, Category.assoc]
  erw [← Category.assoc _ (F.map (U.extendXIso e hn).hom) _, ht, Iso.inv_hom_id_assoc,
    ← Category.assoc (b.f n), H.map_comp, H.map_comp]
  infer_instance

variable (q : ∀ j, (P.extend e).X j ⟶ (W.extend e).X j)

include π in
/-- The local chain comparison passes to the extended complexes
for any family extending the given graded map, by
`CategoryTheory.Functor.mapHomologicalComplexExtendIso_hom_app_f`
and `HomologicalComplex.quasiIso_extendMap_iff`. -/
theorem ChainStalkComparison.extend
    (hq : ∀ n j (h : embeddingDownNat.f n = j), q j =
      (P.extendXIso e h).hom ≫ π n ≫ (W.extendXIso e h).inv)
    (x : X) (hx : ChainStalkComparison i P W π x) :
    StalkComparison i (P.extend e) (W.extend e) q x := by
  obtain ⟨K, b, hK, hb, hi⟩ := hx
  let F := stalk (i x)
  let H := ModuleCat.extendScalars.{u,u,u} (i.stalkMap x).hom
  let u := (F.mapHomologicalComplexExtendIso e).hom.app P
  have hu : IsIso u := ((F.mapHomologicalComplexExtendIso e).app P).isIso_hom
  have : QuasiIso (extendMap b e) := (quasiIso_extendMap_iff b e).mpr hb
  refine ⟨K.extend e, extendMap b e ≫ u, inferInstance,
    (quasiIso_iff_comp_right _ u).mpr this, fun j => ?_⟩
  by_cases h : ∃ n, embeddingDownNat.f n = j
  · obtain ⟨n, hn⟩ := h
    rw [hq n j hn]
    exact isIso_extend_component F H P W b n j hn (π n) (hi n)
  · push Not at h
    have hs := K.isZero_extend_X e j h
    have ht := F.map_isZero (W.isZero_extend_X e j h)
    let g := (extendMap b e ≫ u).f j ≫ F.map (q j)
    have : IsIso g := hs.isIso ht g
    exact H.map_isIso g

/-- If a functor preserving zero morphisms, from a category with a zero
object, kills all the successive differentials of a nonnegative chain
complex, it kills every differential of the extension to cochain degrees. -/
theorem map_extend_d_zero {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroObject C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : ChainComplex C ℕ)
    (h : ∀ n, F.map (K.d (n + 1) n) = 0) (j k : ℤ) :
    F.map ((K.extend e).d j k) = 0 := by
  by_cases hj : ∃ n, embeddingDownNat.f n = j
  · obtain ⟨m, hm⟩ := hj
    by_cases hk : ∃ n, embeddingDownNat.f n = k
    · obtain ⟨n, hn⟩ := hk
      rw [extend_d_eq _ _ hm hn, F.map_comp, F.map_comp]
      by_cases he : m = n + 1
      · subst m
        rw [h, zero_comp, comp_zero]
      · rw [K.shape m n (by simpa [down_Rel] using Ne.symm he), F.map_zero, zero_comp, comp_zero]
    · push Not at hk
      rw [(K.isZero_extend_X e k hk).eq_of_tgt ((K.extend e).d j k) 0, F.map_zero]
  · push Not at hj
    rw [(K.isZero_extend_X e j hj).eq_of_src ((K.extend e).d j k) 0, F.map_zero]

variable {k : Type u} [Field k] (p : Y ⟶ Spec (.of k))

include p in
/-- For a closed immersion into a scheme over a field, assume the
derived functors exist. Suppose a nonnegative chain complex resolves
the direct image of the unit and its differentials vanish over each
source stalk. If a graded map to a zero-differential complex satisfies
`ChainStalkComparison` at each source point, then the derived
self-intersection is formal. Apply `isFormal_of_stalkComparison`
after extension by zero. -/
theorem isFormal_of_chainComparison [IsClosedImmersion i] [HasDerivedPullbacks.{u}]
    [HasDerivedPushforwards.{u}]
    (a : P ⟶ (ChainComplex.single₀ Y.Modules).obj
      ((pushforward i).obj (SheafOfModules.unit X.ringCatSheaf))) [QuasiIso a]
    (hP : ∀ n x, (ModuleCat.extendScalars (i.stalkMap x).hom).map
      ((stalk (i x)).map (P.d (n + 1) n)) = 0)
    (hW : ∀ n, W.d (n + 1) n = 0)
    (h : ∀ x, ChainStalkComparison i P W π x) : IsFormal (selfIntersection i) := by
  obtain ⟨g, hg⟩ := exists_extend_graded P W π
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let u : ((ChainComplex.single₀ Y.Modules).obj ((pushforward i).obj M)).extend e ≅
      directUnit i :=
    extendSingleIso e ((pushforward i).obj M) 0 0 (by simp) ≪≫
      ((singleMapHomologicalComplex (pushforward i) (up ℤ) 0).app M).symm
  have ha : QuasiIso (extendMap a e) := (quasiIso_extendMap_iff a e).mpr inferInstance
  have : QuasiIso (extendMap a e ≫ u.hom) := (quasiIso_iff_comp_right _ u.hom).mpr ha
  refine isFormal_of_stalkComparison p i g 0 (extendMap a e ≫ u.hom) ?_ ?_ ?_
  · intro j x
    let F := ModuleCat.extendScalars.{u,u,u} (i.stalkMap x).hom
    exact map_extend_d_zero (stalk (i x) ⋙ F) P (fun n => hP n x) j (j + 1)
  · exact fun j k => map_extend_d_zero (𝟭 Y.Modules) W hW j k
  · exact fun x => ChainStalkComparison.extend i π g hg x (h x)

end MathlibExt.AlgebraicGeometry.DerivedSelfIntersections
