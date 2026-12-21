/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
import Mathlib.CategoryTheory.Limits.Indization.IndObject
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Topology.Sets.Compacts
import Mathlib.Topology.Sheaves.Skyscraper

/-!
# Ordinary sheaves as ind-objects of compactly supported sheaves

For a sheaf $F$ of vector spaces on a locally compact Hausdorff space $X$, index the
presentation of its restricted Yoneda presheaf by the compact subsets $K$ of $X$.
At $K$ take the kernel of the map from $F$ to the product of the skyscrapers of its
stalks outside the interior of $K$. This is the largest subsheaf of $F$ with zero
stalks there. Its support lies in $K$ since $K$ is closed. Every compactly supported
sheaf has support in the interior of some such $K$, so maps from it to $F$ factor
through that stage, uniquely because the stage is a subsheaf.
-/

namespace WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels

-- Kill the maps to the skyscrapers of the stalks outside the prescribed open set.
private theorem exists_compact_stage {k : Type} [Field k] {X : TopCat.{0}} [T2Space X]
    (F : OrdinarySheaf k X) (K : Compacts X) :
    ∃ (H : CompactSheaf k X) (ι : H.obj ⟶ F), Mono ι ∧
      (∀ x ∉ interior (K : Set X), IsZero (H.obj.presheaf.stalk x)) ∧
      ∀ (G : OrdinarySheaf k X), (∀ x ∉ interior (K : Set X), IsZero (G.presheaf.stalk x)) →
        ∀ f : G ⟶ F, ∃ g : G ⟶ H.obj, g ≫ ι = f := by
  classical
  let J := {x : X // x ∉ interior (K : Set X)}
  let S (x : J) : OrdinarySheaf k X := skyscraperSheaf x.val (F.presheaf.stalk x.val)
  let a (x : J) : F ⟶ S x := (stalkSkyscraperSheafAdjunction x.val).unit.app F
  let p : F ⟶ ∏ᶜ S := Pi.lift a
  have hz (x : X) (hx : x ∉ interior (K : Set X)) : IsZero ((kernel p).presheaf.stalk x) := by
    let L := TopCat.Sheaf.forget (ModuleCat.{0} k) X ⋙ TopCat.Presheaf.stalkFunctor _ x
    let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat.{0} k) x
    have h : kernel.ι p ≫ adj.unit.app F = 0 := by
      change kernel.ι p ≫ a ⟨x, hx⟩ = 0
      rw [← Pi.lift_comp_π a ⟨x, hx⟩, ← Category.assoc, kernel.condition, zero_comp]
    -- Under the adjunction this equation says the stalk of the inclusion is zero.
    have h' : L.map (kernel.ι p) = 0 := by
      have e := congrArg (adj.homEquiv (kernel p) (L.obj F)).symm h
      rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_symm_unit, Category.comp_id,
        adj.homEquiv_counit, Functor.map_zero, zero_comp] at e
      exact e
    apply (IsZero.iff_id_eq_zero (L.obj (kernel p))).2
    apply (cancel_mono (L.map (kernel.ι p))).1
    rw [Category.id_comp, zero_comp, h']
  have hc : IsCompactSupported k X (kernel p) := by
    apply K.isCompact.of_isClosed_subset isClosed_closure
    exact (ordinarySupport_subset_iff k X _ K.isCompact.isClosed).2
      fun x hx ↦ hz x (fun h ↦ hx (interior_subset h))
  refine ⟨⟨kernel p, hc⟩, kernel.ι p, inferInstance, hz, ?_⟩
  intro G hG f
  have h : f ≫ p = 0 := by
    apply Pi.hom_ext
    intro x
    rw [Category.assoc, zero_comp, Pi.lift_comp_π]
    let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat.{0} k) x.val
    apply (adj.homEquiv G (F.presheaf.stalk x.val)).symm.injective
    exact (hG x.val x.property).eq_of_src _ _
  exact ⟨kernel.lift p f h, kernel.lift_ι p f h⟩

/-- Let $k$ be a field and $X$ a locally compact Hausdorff space. For every sheaf $F$ of
$k$-vector spaces on $X$, the contravariant functor sending a compactly supported sheaf $G$
of $k$-vector spaces on $X$ to $\operatorname{Hom}(G,F)$ is a small filtered colimit of
representable presheaves. -/
public theorem actual_ordinary_ind_source (k : Type) [Field k] (X : TopCat.{0})
    [LocallyCompactSpace X] [T2Space X] : OrdinaryIndSource k X := by
  refine ⟨fun F ↦ ?_⟩
  choose H ι hmono hz hlift using exists_compact_stage F
  have hmap {K L : Compacts X} (i : K ⟶ L) : ∃ g : (H K).obj ⟶ (H L).obj, g ≫ ι L = ι K :=
    hlift L (H K).obj (fun x hx ↦ hz K x fun h ↦ hx (interior_mono (leOfHom i) h)) (ι K)
  let D : Compacts X ⥤ CompactSheaf k X :=
    { obj := H
      map := fun i ↦ ObjectProperty.homMk (hmap i).choose
      map_id := by
        intro K
        apply ObjectProperty.hom_ext
        apply (cancel_mono (ι K)).1
        exact (hmap (𝟙 K)).choose_spec.trans (Category.id_comp (ι K)).symm
      map_comp := by
        intro K L M i j
        apply ObjectProperty.hom_ext
        apply (cancel_mono (ι M)).1
        change (hmap (i ≫ j)).choose ≫ ι M = ((hmap i).choose ≫ (hmap j).choose) ≫ ι M
        rw [Category.assoc, (hmap j).choose_spec, (hmap i).choose_spec,
          (hmap (i ≫ j)).choose_spec] }
  let A := (ordinaryRealization k X).obj F
  let c : Cocone (D ⋙ yoneda) :=
    { pt := A
      ι :=
        { app := fun K ↦ yonedaEquiv.symm (ι K)
          naturality := by
            intro K L i
            change yoneda.map (D.map i) ≫ yonedaEquiv.symm (ι L) =
              yonedaEquiv.symm (ι K) ≫ 𝟙 A
            rw [Category.comp_id]
            refine (yonedaEquiv_symm_naturality_left (D.map i) A (ι L)).trans ?_
            exact congrArg (yonedaEquiv (X := H K) (F := A)).symm (hmap i).choose_spec } }
  refine IsIndObject.mk (IndObjectPresentation.ofCocone c ?_)
  apply evaluationJointlyReflectsColimits
  intro G
  apply Types.FilteredColimit.isColimitOf'
  · intro f
    obtain ⟨s, hs, hsub⟩ := exists_compact_superset
      ((isCompactSupported_iff k X _).1 G.unop.property)
    let K : Compacts X := ⟨s, hs⟩
    obtain ⟨g, hg⟩ := hlift K G.unop.obj (fun x hx ↦
      (ordinarySupport_subset_iff k X G.unop.obj isClosed_closure).1 Set.Subset.rfl x
        (fun h ↦ hx (hsub h))) f
    exact ⟨K, ObjectProperty.homMk g, hg.symm⟩
  · intro K f g h
    have e : f = g := ObjectProperty.hom_ext _ ((cancel_mono (ι K)).1 h)
    exact ⟨K, 𝟙 K, by rw [e]⟩

end WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests
