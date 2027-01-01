/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.FullEnhancedSubcategory
public import MathlibExt.AlgebraicTopology.InitialSectionLifting.RelativeHorn
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Restricting a single transport to a full enhanced subcategory

A special outer horn of dimension at least two already contains all
the vertices of the requested filler. For lifting a single edge we
need a separate closure condition at its target.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace MathlibExt.AlgebraicTopology.InitialSectionLifting

open CategoricalCocartesianSections

variable {E B : SSet.{u}} (p : E ⟶ B) (P : E _⦋0⦌ → Prop)

private lemma restrict_edge (e : (E.fullEnhancedSubcategory P).toSSet _⦋1⦌)
    (he : IsCocartesianEdge p e.val) :
    IsCocartesianEdge ((E.fullEnhancedSubcategory P).ι ≫ p) e := by
  intro n a b j hj hje hab
  let i := (E.fullEnhancedSubcategory P).ι
  obtain ⟨c, hc, hp⟩ := he n (a ≫ i) b j hj
    (by rw [← Category.assoc, hje, SSet.yonedaEquiv_symm_comp]; rfl)
    (by rw [Category.assoc]; exact hab)
  have : HasLiftingProperty Λ[n + 2, 0].ι i :=
    hasLiftingProperty_fullEnhancedSubcategory_ι P _ fun y ↦ ⟨⟨y, by simp⟩, rfl⟩
  have sq : CommSq a Λ[n + 2, 0].ι i c := ⟨hc.symm⟩
  exact ⟨sq.lift, sq.fac_left, by rw [← Category.assoc, sq.fac_right, hp]⟩

/-- Transport over a fixed edge restricts to a full enhanced subcategory
if its vertices are closed under targets of cocartesian lifts of that edge.
The special outer horns restrict by `hasLiftingProperty_fullEnhancedSubcategory_ι`. -/
public lemma restrict_transport (b : B _⦋1⦌) (h : Transports p b)
    (hc : ∀ {x y : E _⦋0⦌} (e : E.Edge x y), p.app _ e.edge = b →
      IsCocartesianEdge p e.edge → P x → P y) :
    Transports ((E.fullEnhancedSubcategory P).ι ≫ p) b := by
  intro x hx
  obtain ⟨e, hs, hp, he⟩ := h x.val hx
  have h₀ := (mem_fullEnhancedSubcategory_obj_zero_iff P _).mp x.property
  have h₁ : P (E.δ 0 e) := hc (Edge.mk e hs rfl) hp he h₀
  have hm : e ∈ (E.fullEnhancedSubcategory P).obj _ := by
    rw [mem_fullEnhancedSubcategory_obj_iff_forall_fin]
    rw [Fin.forall_fin_two]
    constructor
    · rw [← SimplexCategory.δ_one_eq_const]
      exact hs.symm ▸ h₀
    · rw [← SimplexCategory.δ_zero_eq_const]
      exact h₁
  exact ⟨⟨e, hm⟩, Subtype.ext hs, hp, restrict_edge p P _ he⟩

end MathlibExt.AlgebraicTopology.InitialSectionLifting
