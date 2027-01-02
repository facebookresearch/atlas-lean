/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.Excision.Excision
public import MathlibExt.Topology.Category.TopCat.NeighborhoodDeformation
import MathlibExt.Topology.Category.TopCat.PushoutComplement
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# Relative singular chains of a cobase change

Let `i : K ⟶ L` be an embedding with a neighborhood deformation and let `r : A ⟶ Y` be its cobase
change along an arbitrary map `K ⟶ A`. If `r` is an embedding, then the map of relative singular
chain complexes `C(L, K) ⟶ C(Y, A)` is a quasi-isomorphism. The file also records that homotopy
equivalences, and maps of pairs which are quasi-isomorphisms on both spaces, induce
quasi-isomorphisms.
-/

public noncomputable section

open CategoryTheory Limits Topology
open scoped unitInterval

universe u

namespace AlgebraicTopology

variable (G : AddCommGrpCat.{u})

/-- A map of pairs which induces quasi-isomorphisms on the singular chains of both spaces induces
a quasi-isomorphism on relative singular chains. -/
theorem quasiIso_relativeSingularChain_map {P Q : TopPair.{u}} (φ : P ⟶ Q)
    (h₁ : QuasiIso
      (((singularChainComplexFunctor AddCommGrpCat.{u}).obj G).map (TopPair.Hom.fst φ)))
    (h₂ : QuasiIso
      (((singularChainComplexFunctor AddCommGrpCat.{u}).obj G).map (TopPair.Hom.snd φ))) :
    QuasiIso ((relativeSingularChainFunctor AddCommGrpCat.{u} G).map φ) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃
    ((singularPairShortComplexFunctor AddCommGrpCat.{u} G).map φ)
    (singularPairShortComplex_shortExact _ G P) (singularPairShortComplex_shortExact _ G Q) h₂ h₁

/-- A homotopy equivalence induces a quasi-isomorphism of singular chain complexes. -/
theorem quasiIso_singularChain_of_homotopy {X Y : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : ContinuousMap.Homotopic (g.hom.comp f.hom) (ContinuousMap.id X))
    (hgf : ContinuousMap.Homotopic (f.hom.comp g.hom) (ContinuousMap.id Y)) :
    QuasiIso (((singularChainComplexFunctor AddCommGrpCat.{u}).obj G).map f) := by
  let T := (singularChainComplexFunctor AddCommGrpCat.{u}).obj G
  let H : TopCat.Homotopy (f ≫ g) (𝟙 X) := hfg.some
  let H' : TopCat.Homotopy (g ≫ f) (𝟙 Y) := hgf.some
  let e : HomotopyEquiv (T.obj X) (T.obj Y) :=
    { hom := T.map f
      inv := T.map g
      homotopyHomInvId := by
        rw [← T.map_comp, ← T.map_id]; exact H.singularChainComplexFunctorObjMap G
      homotopyInvHomId := by
        rw [← T.map_comp, ← T.map_id]; exact H'.singularChainComplexFunctorObjMap G }
  exact e.quasiIso_hom

section Neighborhood

variable {K L : TopCat.{u}} {i : K ⟶ L}

/-- If an embedding has a neighborhood deformation, then its source and the points of height less
than one have the same singular chains up to quasi-isomorphism. -/
theorem quasiIso_toNbhd (c : TopCat.NeighborhoodDeformation i) (hi : IsEmbedding i) :
    QuasiIso (((singularChainComplexFunctor AddCommGrpCat.{u}).obj G).map c.toNbhd) := by
  let e := hi.toHomeomorph
  let r : TopCat.of c.nbhd ⟶ K := TopCat.ofHom
    ⟨fun x => e.symm ⟨c.path x.1 1, c.path_one x.1 x.2⟩, by
      refine e.symm.continuous.comp (Continuous.subtype_mk ?_ _)
      exact (ContinuousEvalConst.continuous_eval_const 1).comp
        (c.path.continuous.comp continuous_subtype_val)⟩
  have hr (x : c.nbhd) : i (r x) = c.path x.1 1 := congrArg Subtype.val (e.apply_symm_apply _)
  refine quasiIso_singularChain_of_homotopy G c.toNbhd r ?_ ?_
  · have : r.hom.comp c.toNbhd.hom = ContinuousMap.id K := by
      ext x
      exact hi.injective ((hr _).trans (c.path_base x 1))
    rw [this]
  · refine ⟨ContinuousMap.Homotopy.symm ?_⟩
    exact
      { toFun := fun p => ⟨c.path p.2.1 p.1, c.height_path _ _ p.2.2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact continuous_eval.comp ((c.path.continuous.comp
            (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)
        map_zero_left := fun x => Subtype.ext (c.path_zero x.1)
        map_one_left := fun x => Subtype.ext (hr x).symm }

private theorem quasiIso_toSet (c : TopCat.NeighborhoodDeformation i) (hi : IsEmbedding i)
    {W : Set L} (hW : W = c.nbhd) (h : ∀ x, i x ∈ W) :
    QuasiIso (((singularChainComplexFunctor AddCommGrpCat.{u}).obj G).map
      (TopCat.ofHom (Y := W) ⟨fun x => ⟨i x, h x⟩, by fun_prop⟩)) := by
  subst hW
  exact quasiIso_toNbhd G c hi

end Neighborhood

variable {K L A Y : TopCat.{u}} {a : K ⟶ A} {i : K ⟶ L} {r : A ⟶ Y} {b : L ⟶ Y}

private theorem isIso_singularChain_restrictPreimage (sq : IsPushout a i r b) {V : Set Y}
    (hV : IsOpen V) (hr : V ⊆ (Set.range r)ᶜ) :
    IsIso (((singularChainComplexFunctor AddCommGrpCat.{u}).obj G).map
      (TopCat.ofHom (X := b ⁻¹' V) (Y := V)
        ⟨V.restrictPreimage b, b.hom.continuous.restrictPreimage⟩)) := by
  have h := TopCat.isHomeomorph_restrictPreimage_inr_of_isPushout sq hV
    (Set.eq_empty_of_forall_notMem fun x hx => hr hx ⟨x, rfl⟩)
    ((Set.preimage_mono hr).trans (TopCat.preimage_compl_range_of_isPushout sq).subset)
  have : IsIso (TopCat.ofHom (X := b ⁻¹' V) (Y := V)
      ⟨V.restrictPreimage b, b.hom.continuous.restrictPreimage⟩) :=
    TopCat.isIso_iff_isHomeomorph _ |>.2 h
  infer_instance

/-- **Relative singular chains of a cobase change.** Let `r : A ⟶ Y` be the cobase change of an
embedding `i : K ⟶ L` with a neighborhood deformation, and suppose that `r` is an embedding. Then
the map of pairs `(L, K) ⟶ (Y, A)` induces a quasi-isomorphism of relative singular chain
complexes. -/
theorem quasiIso_relativeSingularChain_of_isPushout (sq : IsPushout a i r b)
    (c : TopCat.NeighborhoodDeformation i) (hi : IsEmbedding i) (hr : IsEmbedding r) :
    QuasiIso ((relativeSingularChainFunctor AddCommGrpCat.{u} G).map
      (TopPair.ofHom b a sq.w : TopPair.of i hi ⟶ TopPair.of r hr)) := by
  let c' := c.pushout sq
  let U := c'.nbhd
  let V : Set Y := (Set.range r)ᶜ
  have hV : IsOpen V := by
    have : V = c'.height ⁻¹' {0}ᶜ := by
      ext x; exact not_congr (c'.height_eq_zero_iff x).symm
    rw [this]
    exact isOpen_compl_singleton.preimage c'.height.continuous
  have hU : b ⁻¹' U = c.nbhd := by
    ext x
    change (c.pushout sq).height (b x) < 1 ↔ c.height x < 1
    rw [TopCat.NeighborhoodDeformation.height_pushout]
  let F := relativeSingularChainFunctor AddCommGrpCat.{u} G
  let excL := excisionTopPairHom L (b ⁻¹' U) (b ⁻¹' V)
  let excY := excisionTopPairHom Y U V
  have hcY : (Set.univ : Set Y) ⊆ interior U ∪ interior V := by
    rw [c'.isOpen_nbhd.interior_eq, hV.interior_eq]
    intro x _
    by_cases hx : x ∈ Set.range r
    · refine Or.inl ?_
      change c'.height x < 1
      rw [(c'.height_eq_zero_iff x).2 hx]; exact one_pos
    · exact Or.inr hx
  have hcL : (Set.univ : Set L) ⊆ interior (b ⁻¹' U) ∪ interior (b ⁻¹' V) := by
    rw [(c'.isOpen_nbhd.preimage b.hom.continuous).interior_eq,
      (hV.preimage b.hom.continuous).interior_eq]
    intro x _
    have := hcY (Set.mem_univ (b x))
    rwa [c'.isOpen_nbhd.interior_eq, hV.interior_eq] at this
  have hexcL : QuasiIso (F.map excL) := excisionMap_quasiIso L _ _ G hcL
  have hexcY : QuasiIso (F.map excY) := excisionMap_quasiIso Y _ _ G hcY
  -- The comparison of the pairs outside the images of `K` and `A`.
  let φ₃ : excisionSourcePair L (b ⁻¹' U) (b ⁻¹' V) ⟶ excisionSourcePair Y U V :=
    TopPair.ofHom
      (TopCat.ofHom (X := b ⁻¹' V) (Y := V)
        ⟨V.restrictPreimage b, b.hom.continuous.restrictPreimage⟩)
      (TopCat.ofHom (X := b ⁻¹' (U ∩ V)) (Y := ↑(U ∩ V))
        ⟨(U ∩ V).restrictPreimage b, b.hom.continuous.restrictPreimage⟩) rfl
  have h₃ : QuasiIso (F.map φ₃) := by
    have := isIso_singularChain_restrictPreimage G sq hV subset_rfl
    have := isIso_singularChain_restrictPreimage G sq (c'.isOpen_nbhd.inter hV)
      Set.inter_subset_right
    refine quasiIso_relativeSingularChain_map G φ₃ ?_ ?_
    · change QuasiIso (((singularChainComplexFunctor AddCommGrpCat.{u}).obj G).map
        (TopCat.ofHom (X := b ⁻¹' V) (Y := V) ⟨V.restrictPreimage b, _⟩))
      infer_instance
    · change QuasiIso (((singularChainComplexFunctor AddCommGrpCat.{u}).obj G).map
        (TopCat.ofHom (X := b ⁻¹' (U ∩ V)) (Y := ↑(U ∩ V)) ⟨(U ∩ V).restrictPreimage b, _⟩))
      infer_instance
  -- The comparison of the pairs with the neighbourhoods of the images of `K` and `A`.
  let φ₂ : excisionTargetPair L (b ⁻¹' U) ⟶ excisionTargetPair Y U :=
    TopPair.ofHom b (TopCat.ofHom (X := b ⁻¹' U) (Y := U)
      ⟨U.restrictPreimage b, b.hom.continuous.restrictPreimage⟩) rfl
  have h₂ : QuasiIso (F.map φ₂) := by
    have h : QuasiIso (F.map excL ≫ F.map φ₂) := by
      rw [← F.map_comp, show excL ≫ φ₂ = φ₃ ≫ excY from rfl, F.map_comp]
      infer_instance
    exact quasiIso_of_comp_left (F.map excL) _
  have hiU (x : K) : i x ∈ b ⁻¹' U := by rw [hU]; exact (c.toNbhd x).2
  let α : TopPair.of i hi ⟶ excisionTargetPair L (b ⁻¹' U) :=
    TopPair.ofHom (𝟙 L) (TopCat.ofHom ⟨fun x => ⟨i x, hiU x⟩, by fun_prop⟩) rfl
  let β : TopPair.of r hr ⟶ excisionTargetPair Y U := TopPair.ofHom (𝟙 Y) c'.toNbhd rfl
  have hid (X : TopCat.{u}) :
      QuasiIso (((singularChainComplexFunctor AddCommGrpCat.{u}).obj G).map (𝟙 X)) := by
    infer_instance
  have hα : QuasiIso (F.map α) := quasiIso_relativeSingularChain_map G α (hid L)
    (quasiIso_toSet G c hi hU hiU)
  have hβ : QuasiIso (F.map β) := quasiIso_relativeSingularChain_map G β (hid Y)
    (quasiIso_toNbhd G c' hr)
  have h : QuasiIso (F.map (TopPair.ofHom b a sq.w : TopPair.of i hi ⟶ TopPair.of r hr) ≫
      F.map β) := by
    rw [← F.map_comp, show (TopPair.ofHom b a sq.w : TopPair.of i hi ⟶ TopPair.of r hr) ≫ β =
      α ≫ φ₂ from MorphismProperty.Arrow.Hom.ext
        (by ext x; exact Subtype.ext (ConcreteCategory.congr_hom sq.w x)) rfl, F.map_comp]
    infer_instance
  exact quasiIso_of_comp_right _ (F.map β)

end AlgebraicTopology
