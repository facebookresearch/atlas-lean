/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiKunneth.SkyscraperCoefficients
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The edge map for sheaves split by closed covers

Let `W` and `Y` be compact Hausdorff spaces and let `p₁ : W ⟶ X` and `p₂ : W ⟶ Y` satisfy
`HasFibreSections`. The edge map `Hⁿ(X) ⊗ Γ(Y, F) → Hⁿ(W, p₂^* F)` is injective for every rational
sheaf `F` on `Y`, by the case of sheaves supported at one point. When `F` is split by covers, for
instance injective, it is bijective (`HasFibreSections.bijective_edgeMap`): a class is in the image
near each fibre of `p₂`, and the splitting of `F` adds up the local solutions.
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

/-- A tensor over a field vanishes when its images under a jointly injective family vanish. -/
private theorem tensor_eq_zero_of_forall {V M : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup M]
    [Module ℚ M] {ι : Type*} {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module ℚ (N i)]
    (g : ∀ i, M →ₗ[ℚ] N i) (hg : ∀ m, (∀ i, g i m = 0) → m = 0) (α : V ⊗[ℚ] M)
    (h : ∀ i, (g i).lTensor V α = 0) : α = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ V
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  rw [map_zero]
  ext k
  apply hg
  intro i
  have h1 : g i (TensorProduct.equivFinsuppOfBasisLeft b α k) =
      TensorProduct.equivFinsuppOfBasisLeft b ((g i).lTensor V α) k := by
    clear h
    induction α with
    | tmul v m =>
      rw [LinearMap.lTensor_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
    | add a c ha hc => simp only [map_add, Finsupp.add_apply, ha, hc]
  rw [h1, h i, map_zero, Finsupp.zero_apply]

variable {p₁ : W ⟶ X} {p₂ : W ⟶ Y} [CompactSpace W] [T2Space W] [CompactSpace Y] [T2Space Y]

omit [CompactSpace Y] in
private theorem supported_restr_singleton (y : Y) (F : RationalSheaf Y) :
    ∀ z ∉ ({y} : Set Y),
      IsZero ((st z).obj ((restr (⟨{y}, isClosed_singleton⟩ : Closeds Y)).obj F)) :=
  (isRestr_toRestr (⟨{y}, isClosed_singleton⟩ : Closeds Y) F).zero

/-- The edge map is injective for all coefficient sheaves. -/
private theorem HasFibreSections.injective_edgeMap (h : HasFibreSections p₁ p₂)
    (F : RationalSheaf Y)
    (n : ℕ) : Function.Injective (edgeMap p₁ p₂ F n) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  refine tensor_eq_zero_of_forall (fun y : Y => Linear.rightComp ℚ (rationalConstantSheaf Y)
    ((toRestr (⟨{y}, isClosed_singleton⟩ : Closeds Y)).app F)) (fun t ht => ?_) α fun y => ?_
  · refine val_ext fun y => ?_
    have h1 := (isRestr_toRestr (⟨{y}, isClosed_singleton⟩ : Closeds Y) F).iso y rfl
    apply (ConcreteCategory.bijective_of_isIso ((st y).map
      ((toRestr (⟨{y}, isClosed_singleton⟩ : Closeds Y)).app F))).1
    rw [← val_comp, val_zero]
    refine (congrArg (fun a => val a y) (ht y)).trans ?_
    exact (val_zero y).trans (map_zero _).symm
  · apply (h.bijective_edgeMap_of_supported (supported_restr_singleton y F) n).1
    refine (pairing_naturality (pb p₂) (edgeCls p₁ p₂ n) _ α).trans ?_
    rw [hα, Ext.zero_comp, map_zero]

omit [T2Space W] [CompactSpace Y] in
/-- Neighbourhoods of a fibre of a continuous map from a compact space to a Hausdorff space contain
the preimage of a neighbourhood of the point. -/
private theorem exists_open_preimage_subset (p : W ⟶ Y) (y : Y) (O : Opens W) (hO : p ⁻¹' {y} ⊆ O) :
    ∃ V : Opens Y, y ∈ V ∧ p ⁻¹' V ⊆ O := by
  have hc : IsClosedMap p := p.hom.continuous.isClosedMap
  refine ⟨⟨(p '' (O : Set W)ᶜ)ᶜ, (hc _ O.isOpen.isClosed_compl).isOpen_compl⟩, ?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    exact hw (hO rfl)
  · intro w hw
    by_contra h
    exact hw ⟨w, h, rfl⟩

/-- The edge map is surjective for the coefficient sheaves split by covers. -/
private theorem HasFibreSections.surjective_edgeMap (h : HasFibreSections p₁ p₂)
    {F : RationalSheaf Y}
    (hF : SplitByCovers F) (n : ℕ) : Function.Surjective (edgeMap p₁ p₂ F n) := by
  intro β
  have hloc (y : Y) : ∃ V : Opens Y, y ∈ V ∧ ∀ N : Closeds Y, (N : Set Y) ⊆ V →
      ∃ α, edgeMap p₁ p₂ ((restr N).obj F) n
        ((Linear.rightComp ℚ (rationalConstantSheaf Y) ((toRestr N).app F)).lTensor _ α) =
          β.comp (Ext.mk₀ ((pb p₂).map ((toRestr N).app F))) (add_zero n) := by
    let S : Closeds Y := ⟨{y}, isClosed_singleton⟩
    obtain ⟨α', hα'⟩ := (h.bijective_edgeMap_of_supported (supported_restr_singleton y F) n).2
      (β.comp (Ext.mk₀ ((pb p₂).map ((toRestr S).app F))) (add_zero n))
    have hs : Function.Surjective (Linear.rightComp ℚ (rationalConstantSheaf Y)
        ((toRestr S).app F)) := fun e => hF.exists_extend S e
    obtain ⟨α, rfl⟩ := LinearMap.lTensor_surjective
      (Ext (rationalConstantSheaf X) (rationalConstantSheaf X) n) hs α'
    let γ := β + -(edgeMap p₁ p₂ F n α)
    have hγ : γ.comp (Ext.mk₀ ((pb p₂).map ((toRestr S).app F))) (add_zero n) = 0 := by
      rw [Ext.add_comp, Ext.neg_comp, ← hα']
      rw [add_neg_eq_zero]
      exact pairing_naturality (pb p₂) (edgeCls p₁ p₂ n) ((toRestr S).app F) α
    let S' : Closeds W := ⟨p₂ ⁻¹' {y}, isClosed_singleton.preimage p₂.hom.continuous⟩
    obtain ⟨r, hr⟩ := ((isRestr_toRestr S F).pullback p₂).exists_desc
      ((toRestr S').app ((pb p₂).obj F)) (isRestr_toRestr S' _).zero
    have hγ' : γ.comp (Ext.mk₀ ((toRestr S').app ((pb p₂).obj F))) (add_zero n) = 0 := by
      rw [← hr, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hγ, Ext.zero_comp]
    obtain ⟨O, hO, hOS⟩ := exists_open_ext_restr_eq_zero n γ S' hγ'
    obtain ⟨V, hV, hVO⟩ := exists_open_preimage_subset p₂ y O hO
    refine ⟨V, hV, fun N hN => ⟨α, ?_⟩⟩
    let N' : Closeds W := ⟨p₂ ⁻¹' N, N.isClosed.preimage p₂.hom.continuous⟩
    obtain ⟨r', hr'⟩ := (isRestr_toRestr N' ((pb p₂).obj F)).exists_desc
      ((pb p₂).map ((toRestr N).app F)) ((isRestr_toRestr N F).pullback p₂).zero
    have hγN : γ.comp (Ext.mk₀ ((pb p₂).map ((toRestr N).app F))) (add_zero n) = 0 := by
      rw [← hr', ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
        hOS N' (fun w hw => hVO (hN hw)), Ext.zero_comp]
    refine (pairing_naturality (pb p₂) (edgeCls p₁ p₂ n) ((toRestr N).app F) α).trans ?_
    rw [Ext.add_comp, Ext.neg_comp, add_neg_eq_zero] at hγN
    exact hγN.symm
  obtain ⟨ι, _, N, hN, hc⟩ := exists_closed_cover _ hloc
  obtain ⟨r, hr⟩ := hF ι N hc
  choose α hα using hN
  refine ⟨∑ i, (Linear.rightComp ℚ (rationalConstantSheaf Y) (r i)).lTensor _
    ((Linear.rightComp ℚ (rationalConstantSheaf Y) ((toRestr (N i)).app F)).lTensor _ (α i)), ?_⟩
  rw [map_sum]
  have h1 (i : ι) : edgeMap p₁ p₂ F n
      ((Linear.rightComp ℚ (rationalConstantSheaf Y) (r i)).lTensor _
        ((Linear.rightComp ℚ (rationalConstantSheaf Y) ((toRestr (N i)).app F)).lTensor _ (α i))) =
        β.comp (Ext.mk₀ ((pb p₂).map ((toRestr (N i)).app F ≫ r i))) (add_zero n) := by
    refine (pairing_naturality (pb p₂) (edgeCls p₁ p₂ n) (r i) _).trans ?_
    refine (congrArg (fun y => Ext.comp y (Ext.mk₀ ((pb p₂).map (r i))) (add_zero n))
      (hα i)).trans ?_
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp]
  simp_rw [h1]
  rw [← comp_mk₀_finsetSum, ← Functor.map_sum, hr, (pb p₂).map_id F, Ext.comp_mk₀_id]

/-- For maps satisfying `HasFibreSections`, with `W` and `Y` compact Hausdorff, the edge map is
bijective in every degree for the sheaves on `Y` split by closed covers, for instance the injective
ones. -/
theorem HasFibreSections.bijective_edgeMap (h : HasFibreSections p₁ p₂) {F : RationalSheaf Y}
    (hF : SplitByCovers F) (n : ℕ) : Function.Bijective (edgeMap p₁ p₂ F n) :=
  ⟨h.injective_edgeMap F n, h.surjective_edgeMap hF n⟩

end MathlibExt.AlgebraicGeometry.BettiKunneth
