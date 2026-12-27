/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.ConnectedComponents
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Connected components of coproducts of simplicial sets

Let `J : Type u`, let `K : J → SSet.{u}` be a family of simplicial sets, and let `c` be a
colimiting coproduct cofan for `K`. Applying the connected-component functor `SSet.π₀Functor`
to `c` gives a colimiting cofan in types. In particular, components belonging to different
summands remain distinct in the coproduct. The family need not consist of connected simplicial
sets; the case of a family of connected simplicial sets is a special case.
-/

@[expose] public section

open CategoryTheory Limits Opposite Simplicial

universe u

namespace SSet

private abbrev discreteSSet (J : Type u) : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj J

private lemma mk_injective_discreteSSet (J : Type u) :
    Function.Injective (π₀.mk (X := discreteSSet J)) := by
  intro x y h
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | rel x y h =>
      obtain ⟨e⟩ := h
      simpa [discreteSSet] using e.src_eq.symm.trans e.tgt_eq
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Send a simplex to (a function of) the connected component of its zeroth vertex. -/
private noncomputable def label (X : SSet.{u}) {T : Type u} (g : π₀ X → T) :
    X ⟶ discreteSSet T where
  app n := ↾fun s => g (π₀.mk (X.map (⦋0⦌.const n.unop 0).op s))
  naturality n m f := by
    ext s
    have h := (π₀.component (π₀.mk (X.map (⦋0⦌.const n.unop 0).op s))).map f
      (show s ∈ (π₀.component (π₀.mk (X.map (⦋0⦌.const n.unop 0).op s))).obj n from rfl)
    exact congrArg g h

private lemma mapπ₀_label_mk (X : SSet.{u}) {T : Type u} (g : π₀ X → T) (x : X _⦋0⦌) :
    mapπ₀ (label X g) (π₀.mk x) = π₀.mk (X := discreteSSet T) (g (π₀.mk x)) := by
  rw [mapπ₀_mk]
  have h1 : (⦋0⦌.const ⦋0⦌ 0 : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 _ := by
    ext i
    fin_cases i
    rfl
  change π₀.mk (X := discreteSSet T) (g (π₀.mk (X.map (⦋0⦌.const ⦋0⦌ 0).op x))) = _
  rw [h1, op_id, CategoryTheory.Functor.map_id]
  rfl

namespace π₀

/-- Let `J : Type u` and `K : J → SSet.{u}`. If `c : Cofan K` is a coproduct cofan with
`hc : IsColimit c`, then `SSet.π₀Functor.mapCocone c` is a colimit cocone in types. Its legs
are the maps on connected components induced by the coproduct inclusions. No connectedness of
the `K j` is assumed; the case where every `K j` is connected is a special case. The name keeps
its `OfConnected` suffix for compatibility. -/
noncomputable opaque isColimitMapCoconeOfIsColimitOfConnected
    {J : Type u} (K : J → SSet.{u})
    (c : Cofan K) (hc : IsColimit c) :
    IsColimit (SSet.π₀Functor.mapCocone c) := by
  let T : Type u := Σ j, π₀ (K j)
  let labelCofan : Cofan K :=
    Cofan.mk (discreteSSet T) (fun j ↦ label (K j) (fun q ↦ (⟨j, q⟩ : T)))
  let labelMap : c.pt ⟶ discreteSSet T := hc.desc labelCofan
  have hlabel (j : J) : c.inj j ≫ labelMap = label (K j) (fun q ↦ (⟨j, q⟩ : T)) :=
    hc.fac labelCofan ⟨j⟩
  have key (j : J) (q : π₀ (K j)) :
      mapπ₀ labelMap (mapπ₀ (c.inj j) q) = π₀.mk (X := discreteSSet T) ⟨j, q⟩ := by
    rw [← mapπ₀_comp_apply, hlabel j]
    induction q using π₀.rec with
    | mk x => exact mapπ₀_label_mk (K j) (fun q ↦ (⟨j, q⟩ : T)) x
  let mappedCofan : Cofan (fun j ↦ π₀ (K j)) :=
    Cofan.mk (π₀ c.pt) (fun j ↦ SSet.π₀Functor.map (c.inj j))
  have hExplicit : IsColimit mappedCofan := by
    apply Nonempty.some
    rw [← Cofan.isColimit_cofanTypes_iff mappedCofan]
    apply CofanTypes.isColimit_mk
    · intro q
      obtain ⟨x, rfl⟩ := q.mk_surjective
      have hc0 := isColimitOfPreserves
        ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)) hc
      obtain ⟨⟨j⟩, y, hy⟩ := Types.jointly_surjective_of_isColimit hc0 x
      refine ⟨j, π₀.mk y, ?_⟩
      change mapπ₀ (c.inj j) (π₀.mk y) = π₀.mk x
      rw [mapπ₀_mk]
      exact congrArg π₀.mk hy
    · intro j q r h
      have h' := congrArg (mapπ₀ labelMap) h
      change mapπ₀ labelMap (mapπ₀ (c.inj j) q) =
        mapπ₀ labelMap (mapπ₀ (c.inj j) r) at h'
      rw [key, key] at h'
      exact eq_of_heq (Sigma.mk.inj (mk_injective_discreteSSet T h')).2
    · intro j k q r h
      have h' := congrArg (mapπ₀ labelMap) h
      change mapπ₀ labelMap (mapπ₀ (c.inj j) q) =
        mapπ₀ labelMap (mapπ₀ (c.inj k) r) at h'
      rw [key, key] at h'
      exact congrArg Sigma.fst (mk_injective_discreteSSet T h')
  let c' : Cofan K := Cofan.mk c.pt (fun j ↦ c.inj j)
  have hmap' : IsColimit (SSet.π₀Functor.mapCocone c') :=
    (isColimitMapCoconeCofanMkEquiv SSet.π₀Functor K
      (fun j ↦ c.inj j)).symm hExplicit
  exact IsColimit.ofIsoColimit hmap' (Cocone.ext (Iso.refl _))

end π₀
end SSet
