/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiKunneth.Edge

/-!
# The edge map for sheaves supported at one point

Let `p₁ : W ⟶ X` and `p₂ : W ⟶ Y` be maps such that, for every point `y` of `Y`, the map `p₁` has a
closed section whose range is the fibre of `p₂` over `y` (`HasFibreSections`). The two projections
of a product of Hausdorff spaces have this property. For a rational sheaf `F` on `Y`, the edge map
`Hⁿ(X) ⊗ Γ(Y, F) → Hⁿ(W, p₂^* F)` sends `e ⊗ t` to the product of the inverse image of `e` with the
inverse image of `t`.

When `W` and `Y` are compact Hausdorff and `F` is supported at one point, the edge map is bijective
(`HasFibreSections.bijective_edgeMap_of_supported`). Such a sheaf is a copower of the restriction of
the constant sheaf to the point, for which the section identifies the fibre with `X`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite CategoryTheory.Abelian
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open scoped TensorProduct

/- The preadditive structure underlying the abelian structure is the one `Ext` uses. -/
attribute [local instance high] CategoryTheory.Abelian.toPreadditive

variable {X Y Z W : TopCat.{0}}

section CopComparison

variable {C D : Type*} [Category* C] [Category* D] (Λ : Type) [HasColimitsOfShape (Discrete Λ) C]
  [HasColimitsOfShape (Discrete Λ) D] (G : C ⥤ D) [PreservesColimitsOfShape (Discrete Λ) G]

/-- A functor preserving coproducts commutes with copowers. -/
private def copComparison (A : C) : (cop Λ).obj (G.obj A) ≅ G.obj ((cop Λ).obj A) :=
  IsColimit.coconePointsIsoOfNatIso (colimit.isColimit ((Functor.const (Discrete Λ)).obj (G.obj A)))
    (isColimitOfPreserves G (colimit.isColimit ((Functor.const (Discrete Λ)).obj A)))
    (Discrete.natIso fun _ => Iso.refl _)

variable {Λ}

private theorem copι_copComparison (l : Λ) (A : C) :
    (copι Λ l).app (G.obj A) ≫ (copComparison Λ G A).hom = G.map ((copι Λ l).app A) :=
  (IsColimit.comp_coconePointsIsoOfNatIso_hom _ _ _ _).trans (Category.id_comp _)

private theorem copProj_copComparison [HasZeroMorphisms C] [HasZeroMorphisms D]
    [G.PreservesZeroMorphisms]
    (s : Set Λ) (A : C) :
    (copProj s).app (G.obj A) ≫ (copComparison Λ G A).hom =
      (copComparison Λ G A).hom ≫ G.map ((copProj s).app A) := by
  apply cop_hom_ext
  intro l
  rw [← Category.assoc, ← Category.assoc, copι_copComparison]
  refine Eq.trans ?_ (G.map_comp _ _)
  by_cases h : l ∈ s
  · rw [copι_copProj_of_mem h, copι_copProj_of_mem h, copι_copComparison]
  · rw [copι_copProj_of_notMem h, copι_copProj_of_notMem h, zero_comp, G.map_zero]

end CopComparison

private theorem val_smul {G : RationalSheaf Z} (c : ℚ) (a : rationalConstantSheaf Z ⟶ G) (z : Z) :
    val (c • a) z = c • val a z := by
  have h : (st z).map (c • a) = c • (st z).map a := (st z).map_smul c a
  exact ConcreteCategory.congr_hom h (one z)

/-- A section of a restriction of the constant sheaf to a point is a multiple of the
restriction morphism. -/
private theorem exists_eq_smul_of_isRestr {F : RationalSheaf Y} {q : rationalConstantSheaf Y ⟶ F}
    {y : Y}
    (hq : IsRestr q {y}) (t : rationalConstantSheaf Y ⟶ F) : ∃ c : ℚ, t = c • q := by
  have := hq.iso y rfl
  obtain ⟨p, hp⟩ := (ConcreteCategory.bijective_of_isIso ((st y).map q)).2 (val t y)
  obtain ⟨c, rfl⟩ := exists_eq_smul_one y p
  refine ⟨c, val_ext fun z => ?_⟩
  by_cases hz : z = y
  · subst hz
    rw [val_smul, ← hp]
    exact map_smul ((st z).map q).hom c (one z)
  · have h0 := hq.zero z hz
    rw [val_eq_zero_of_isZero _ h0, val_eq_zero_of_isZero _ h0]

/-- The property of the two projections of a product used in the Künneth theorem: for every point
`y` of `Y`, the map `p₁` has a section that is a closed embedding with range the fibre of `p₂` over
`y`. The projections of a product of two Hausdorff spaces satisfy it. -/
structure HasFibreSections (p₁ : W ⟶ X) (p₂ : W ⟶ Y) : Prop where
  /-- The closed section of `p₁` with range the fibre of `p₂` over `y`. -/
  exists_section : ∀ y : Y, ∃ s : X ⟶ W, s ≫ p₁ = 𝟙 X ∧ Topology.IsClosedEmbedding s ∧
    Set.range s = p₂ ⁻¹' {y}

section EdgeMap

variable (p₁ : W ⟶ X) (p₂ : W ⟶ Y)

/-- The inverse image on `W` of a cohomology class of `X`, with values in the inverse image of the
constant sheaf of `Y`, as a linear map. -/
def edgeCls (n : ℕ) : Ext (rationalConstantSheaf X) (rationalConstantSheaf X) n →ₗ[ℚ]
    Ext (rationalConstantSheaf W) ((pb p₂).obj (rationalConstantSheaf Y)) n :=
  conjExtₗ (pb p₁) (unitPb p₁).inv ((unitPb p₁).hom ≫ (unitPb p₂).inv) n

private theorem edgeCls_apply (n : ℕ)
    (e : Ext (rationalConstantSheaf X) (rationalConstantSheaf X) n) :
    edgeCls p₁ p₂ n e = (pbExt p₁ e).comp (Ext.mk₀ (unitPb p₂).inv) (add_zero n) := by
  rw [edgeCls, conjExtₗ_apply, pbExt, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

/-- The edge map `Hⁿ(X) ⊗ Γ(Y, F) → Hⁿ(W, p₂^* F)`, sending `e ⊗ t` to the product of the inverse
image of `e` with the inverse image of `t`. -/
abbrev edgeMap (F : RationalSheaf Y) (n : ℕ) :=
  pairing (pb p₂) (edgeCls p₁ p₂ n) F

variable {p₁ p₂}

/-- The edge map is bijective for the restriction of the constant sheaf to a point. -/
private theorem HasFibreSections.bijective_edgeMap_of_isRestr (h : HasFibreSections p₁ p₂) {y : Y}
    {F : RationalSheaf Y} {q : rationalConstantSheaf Y ⟶ F} (hq : IsRestr q {y}) (n : ℕ) :
    Function.Bijective (edgeMap p₁ p₂ F n) := by
  obtain ⟨s, hs, hc, hr⟩ := h.exists_section y
  have hq' : IsRestr ((unitPb p₂).symm.hom ≫ (pb p₂).map q) (Set.range s) := by
    rw [hr]
    exact (hq.pullback p₂).iso_comp (unitPb p₂).symm
  have h1 := bijective_pbExt_comp_restr hs hc hq' n
  have h2 (e : Ext (rationalConstantSheaf X) (rationalConstantSheaf X) n) :
      edgeMap p₁ p₂ F n (e ⊗ₜ q) = (pbExt p₁ e).comp
        (Ext.mk₀ ((unitPb p₂).symm.hom ≫ (pb p₂).map q)) (add_zero n) := by
    refine (pairing_tmul _ _ _ _ _).trans ?_
    rw [edgeCls_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro α hα
    obtain ⟨e, rfl⟩ : ∃ e, α = e ⊗ₜ q := by
      clear hα
      induction α with
      | tmul e t =>
        obtain ⟨c, rfl⟩ := exists_eq_smul_of_isRestr hq t
        exact ⟨c • e, by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']⟩
      | add a b ha hb =>
        obtain ⟨e, rfl⟩ := ha
        obtain ⟨e', rfl⟩ := hb
        exact ⟨e + e', by rw [TensorProduct.add_tmul]⟩
    rw [h2] at hα
    have : e = 0 := h1.1 (hα.trans (by simp [pbExt]))
    rw [this, TensorProduct.zero_tmul]
  · intro β
    obtain ⟨e, he⟩ := h1.2 β
    exact ⟨e ⊗ₜ q, (h2 e).trans he⟩

end EdgeMap

section Skyscraper

variable {F F' : RationalSheaf Y}

/-- The restriction to `S` of a sheaf with zero stalks outside `S` is an isomorphism. -/
theorem IsRestr.isIso_of_supported {q : F ⟶ F'} {S : Set Y} (h : IsRestr q S)
    (hF : ∀ z ∉ S, IsZero ((st z).obj F)) : IsIso q := by
  apply isIso_of_st
  intro z
  by_cases hz : z ∈ S
  · exact h.iso z hz
  · exact ⟨0, (hF z hz).eq_of_src _ _, (h.zero z hz).eq_of_src _ _⟩

/-- For a sheaf supported at a point, every germ at this point is the value of a section. -/
private theorem exists_hom_val_eq [T1Space Y] {y : Y}
    (hF : ∀ z ∉ ({y} : Set Y), IsZero ((st z).obj F))
    (v : (st y).obj F) : ∃ t : rationalConstantSheaf Y ⟶ F, val t y = v := by
  let S : Closeds Y := ⟨{y}, isClosed_singleton⟩
  obtain ⟨O, hO, s, hs⟩ := TopCat.Presheaf.exists_germ_eq F.obj v
  have hSO : (S : Set Y) ⊆ O := by
    intro z hz
    rw [show z = y from hz]
    exact hO
  obtain ⟨t, ht⟩ := exists_section_restr O s S hSO
  have hr := isRestr_toRestr S F
  have := hr.isIso_of_supported hF
  refine ⟨t ≫ inv ((toRestr S).app F), ?_⟩
  rw [val_comp, ht y rfl]
  refine Eq.trans ?_ hs
  have h1 : (st y).map ((toRestr S).app F) ≫ (st y).map (inv ((toRestr S).app F)) = 𝟙 _ := by
    rw [← Functor.map_comp, IsIso.hom_inv_id]
    exact (st y).map_id F
  exact ConcreteCategory.congr_hom h1 _

private theorem IsRestr.exists_eq_smul_val {q : rationalConstantSheaf Y ⟶ F} {y : Y}
    (hq : IsRestr q {y})
    (p : (st y).obj F) : ∃ c : ℚ, p = c • val q y := by
  have := hq.iso y rfl
  obtain ⟨p', hp⟩ := (ConcreteCategory.bijective_of_isIso ((st y).map q)).2 p
  obtain ⟨c, rfl⟩ := exists_eq_smul_one y p'
  exact ⟨c, hp.symm.trans (map_smul ((st y).map q).hom c (one y))⟩

/-- A sheaf supported at a point is a copower of the restriction of the constant sheaf. -/
private theorem exists_iso_cop [T1Space Y] {y : Y} (hF : ∀ z ∉ ({y} : Set Y), IsZero ((st z).obj F))
    {q : rationalConstantSheaf Y ⟶ F'} (hq : IsRestr q {y}) :
    ∃ Λ : Type, Nonempty ((cop Λ).obj F' ≅ F) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ((st y).obj F)
  choose t ht using fun l => exists_hom_val_eq hF (b l)
  choose t' ht' using fun l => hq.exists_desc (t l) hF
  let σ : (cop (Module.Basis.ofVectorSpaceIndex ℚ ((st y).obj F))).obj F' ⟶ F := copDesc t'
  have hσ (l : Module.Basis.ofVectorSpaceIndex ℚ ((st y).obj F)) :
      (st y).map σ ((st y).map ((copι _ l).app F') (val q y)) = b l := by
    have h1 : (copι _ l).app F' ≫ σ = t' l := copι_copDesc t' l
    have h2 := ConcreteCategory.congr_hom (((st y).map_comp _ _).symm.trans
      (congrArg (fun f => (st y).map f) h1)) (val q y)
    refine h2.trans ?_
    rw [← ht l, ← ht' l, val_comp]
  refine ⟨_, ⟨@asIso _ _ _ _ σ (isIso_of_st σ fun z => ?_)⟩⟩
  by_cases hz : z = y
  · subst hz
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · refine (injective_iff_map_eq_zero ((st z).map σ).hom).mpr fun x hx => ?_
      obtain ⟨s, hs⟩ := exists_finset_st_copProj z x
      choose c hc using fun l : Module.Basis.ofVectorSpaceIndex ℚ ((st z).obj F) =>
        hq.exists_eq_smul_val ((st z).map (copπ l F') x)
      have h3 : x = ∑ l ∈ s, c l • (st z).map ((copι _ l).app F') (val q z) := by
        have h4 : (st z).map ((copProj (s : Set _)).app F') =
            ∑ l ∈ s, (st z).map (copπ l F') ≫ (st z).map ((copι _ l).app F') := by
          rw [copProj_eq_sum, Functor.map_sum]
          exact Finset.sum_congr rfl fun l _ => (st z).map_comp _ _
        refine hs.symm.trans ?_
        rw [h4]
        refine (congrArg (fun f : _ →ₗ[ℚ] _ => f x) (ModuleCat.hom_sum _ _)).trans ?_
        rw [LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        refine (congrArg ((st z).map ((copι _ l).app F')) (hc l)).trans ?_
        exact map_smul ((st z).map ((copι _ l).app F')).hom (c l) (val q z)
      have h5 : ∑ l ∈ s, c l • b l = 0 := by
        refine Eq.trans ?_ hx
        rw [h3, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul]
        exact congrArg (c l • ·) (hσ l).symm
      have h6 := linearIndependent_iff'.mp b.linearIndependent s c h5
      rw [h3]
      exact Finset.sum_eq_zero fun l hl => by rw [h6 l hl, zero_smul]
    · have h1 : LinearMap.range ((st z).map σ).hom = ⊤ := by
        rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
        rintro _ ⟨l, rfl⟩
        exact ⟨_, hσ l⟩
      exact LinearMap.range_eq_top.mp h1
  · exact ⟨0, (isZero_st_cop _ (hq.zero z hz)).eq_of_src _ _, (hF z hz).eq_of_src _ _⟩

variable {p₁ : W ⟶ X} {p₂ : W ⟶ Y}

/-- For maps satisfying `HasFibreSections`, with `W` and `Y` compact Hausdorff, the edge map is
bijective in every degree for the sheaves on `Y` supported at one point. -/
theorem HasFibreSections.bijective_edgeMap_of_supported [CompactSpace W] [T2Space W]
    [CompactSpace Y] [T2Space Y] (h : HasFibreSections p₁ p₂) {y : Y}
    (hF : ∀ z ∉ ({y} : Set Y), IsZero ((st z).obj F)) (n : ℕ) :
    Function.Bijective (edgeMap p₁ p₂ F n) := by
  let S : Closeds Y := ⟨{y}, isClosed_singleton⟩
  let Q := (restr S).obj (rationalConstantSheaf Y)
  have hq : IsRestr ((toRestr S).app (rationalConstantSheaf Y)) {y} := isRestr_toRestr S _
  obtain ⟨Λ, ⟨σ⟩⟩ := exists_iso_cop hF hq
  refine bijective_pairing_of_iso _ _ σ ?_
  refine bijective_pairing_cop _ _ (h.bijective_edgeMap_of_isRestr hq n) (fun β => ?_)
    (fun t => ?_)
  · have : PreservesColimitsOfShape (Discrete Λ) (pb p₂) :=
      (pbAdj p₂).leftAdjoint_preservesColimits.preservesColimitsOfShape
    let τ := copComparison Λ (pb p₂) Q
    obtain ⟨s, hs⟩ := exists_finset_ext_copProj n (β.comp (Ext.mk₀ τ.inv) (add_zero n))
    refine ⟨s, ?_⟩
    have h1 := copProj_copComparison (pb p₂) (s : Set Λ) Q
    have h2 : (pb p₂).map ((copProj (s : Set Λ)).app Q) =
        τ.inv ≫ (copProj (s : Set Λ)).app ((pb p₂).obj Q) ≫ τ.hom := by
      rw [h1, Iso.inv_hom_id_assoc]
    rw [h2, ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
      ← Ext.comp_assoc_of_third_deg_zero, hs, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Iso.inv_hom_id, Ext.comp_mk₀_id]
  · obtain ⟨s, hs⟩ := exists_finset_ext_copProj 0 (Ext.mk₀ t)
    refine ⟨s, ?_⟩
    rw [Ext.mk₀_comp_mk₀] at hs
    exact (Ext.mk₀_bijective _ _).1 hs

end Skyscraper

end MathlibExt.AlgebraicGeometry.BettiKunneth
