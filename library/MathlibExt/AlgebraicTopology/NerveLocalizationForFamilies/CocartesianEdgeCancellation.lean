/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.NerveLocalizationForFamilies.EdgeClasses
public import MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Ordinary cancellation over a nerve

A relative zero horn in dimension two gives a factor over an identity.
In dimension three use the two triangles on the same long edge to
compare two such factors.
-/

open CategoryTheory SSet Opposite
open scoped Simplicial

universe u v w

namespace MathlibExt.AlgebraicTopology.NerveLocalization

open CategoricalCocartesianSections SSet.HomotopyCategory

section

variable {E B : SSet.{u}} {x y z : E _⦋0⦌} {p : E ⟶ B}

private lemma factor_triangle {e : E.Edge x y} (he : IsCocartesianEdge p e.edge)
    (d : E.Edge x z) (h : p.app _ e.edge = p.app _ d.edge) :
    ∃ l : E.Edge y z, p.app _ l.edge = B.σ 0 (p.app _ y) ∧
      Nonempty (Edge.CompStruct e l d) := by
  obtain ⟨a, ha, hb⟩ := horn₂₀.isPushout.exists_desc (SSet.yonedaEquiv.symm e.edge)
    (SSet.yonedaEquiv.symm d.edge) (by simp)
  let r := Edge.CompStruct.compId e
  let b := SSet.yonedaEquiv.symm r.simplex ≫ p
  have sq : a ≫ p = Λ[2, 0].ι ≫ b := by
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, ha, ← Category.assoc, horn.ι_ι]
      simp only [b, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, r.d₂]
    · rw [← Category.assoc, hb, ← Category.assoc, horn.ι_ι]
      simp only [b, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, r.d₁]
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
  have hj : horn₂₀.ι₀₁.{u} ≫ Λ[2, 0].ι = firstEdge 0 := by
    rw [horn.ι_ι]
    apply congrArg stdSimplex.map
    ext i
    fin_cases i <;> rfl
  obtain ⟨c, hc, hp⟩ := he 0 a b horn₂₀.ι₀₁ hj ha sq
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective c
  have hs₂ : E.δ 2 s = e.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← ha, ← hc, ← Category.assoc, horn.ι_ι]
  have hs₁ : E.δ 1 s = d.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← hb, ← hc, ← Category.assoc, horn.ι_ι]
  have hs : p.app _ s = p.app _ r.simplex := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
    exact hp
  have hy : E.δ 1 (E.δ 0 s) = y := by
    have t : E.δ 0 (E.δ 2 s) = E.δ 1 (E.δ 0 s) :=
      E.δ_comp_δ_apply (i := 0) (j := 1) (by decide) s
    rw [← t, hs₂, e.tgt_eq]
  have hz : E.δ 0 (E.δ 0 s) = z := by
    have t : E.δ 0 (E.δ 1 s) = E.δ 0 (E.δ 0 s) :=
      E.δ_comp_δ_apply (i := 0) (j := 0) (by decide) s
    rw [← t, hs₁, d.tgt_eq]
  refine ⟨.mk (E.δ 0 s) hy hz, ?_, ⟨.mk s hs₂ rfl hs₁⟩⟩
  change p.app _ (E.δ 0 s) = _
  rw [δ_naturality_apply, hs, ← δ_naturality_apply, r.d₀]
  exact σ_naturality_apply p 0 y

private lemma end_triangle {e : E.Edge x y} (he : IsCocartesianEdge p e.edge)
    {u : E.Edge y y} (t : Edge.CompStruct e u e)
    (ht : p.app _ t.simplex = p.app _ (Edge.CompStruct.compId e).simplex) :
    homMk u = 𝟙 (mk y) := by
  let r := Edge.CompStruct.compId e
  let f (i : Fin 4) (_ : i ≠ 0) : (Δ[2] : SSet.{u}) ⟶ E :=
    SSet.yonedaEquiv.symm (if i = 3 then t.simplex else r.simplex)
  have hf : horn.IsCompatible (i := 0) f := by
    rw [horn.isCompatible_iff]
    intro i j hi hj hij
    have h : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
      fin_cases i <;> fin_cases j <;> first | contradiction | decide
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · change stdSimplex.δ 2 ≫ SSet.yonedaEquiv.symm r.simplex =
        stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm t.simplex
      simp only [stdSimplex.δ_comp_yonedaEquiv_symm, r.d₂, t.d₁]
    · change stdSimplex.δ 2 ≫ SSet.yonedaEquiv.symm r.simplex =
        stdSimplex.δ 2 ≫ SSet.yonedaEquiv.symm t.simplex
      simp only [stdSimplex.δ_comp_yonedaEquiv_symm, r.d₂, t.d₂]
  obtain ⟨a, ha⟩ := hf.exists_desc
  let b := SSet.yonedaEquiv.symm (E.σ 2 r.simplex) ≫ p
  have sq : a ≫ p = Λ[3, 0].ι ≫ b := by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, ha, ← Category.assoc, horn.ι_ι]
    unfold b
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
    have d₁ : E.δ 1 (E.σ 2 r.simplex) = r.simplex := by
      have eq : E.δ 1 (E.σ 2 r.simplex) = E.σ 1 (E.δ 1 r.simplex) :=
        E.δ_comp_σ_of_le_apply (i := 1) (j := 1) (by decide) _
      rw [eq, r.d₁]
      rfl
    have d₂ : E.δ 2 (E.σ 2 r.simplex) = r.simplex := E.δ_comp_σ_self_apply 2 _
    have d₃ : E.δ 3 (E.σ 2 r.simplex) = r.simplex := E.δ_comp_σ_succ_apply 2 _
    have h : j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> first | contradiction | decide
    rcases h with rfl | rfl | rfl
    · rw [d₁]; rfl
    · rw [d₂]; rfl
    · change SSet.yonedaEquiv.symm t.simplex ≫ p = SSet.yonedaEquiv.symm (E.δ 3 _) ≫ p
      rw [d₃, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, ht]
  let j := stdSimplex.δ (2 : Fin 3) ≫ horn.ι.{u} 0 (3 : Fin 4) (by decide)
  have hj : j ≫ Λ[3, 0].ι = firstEdge 1 := by
    unfold j
    rw [Category.assoc, horn.ι_ι]
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
    rw [← stdSimplex.map_comp]
    apply congrArg stdSimplex.map
    ext i
    fin_cases i <;> rfl
  have hja : j ≫ a = SSet.yonedaEquiv.symm e.edge := by
    unfold j
    rw [Category.assoc, ha]
    change stdSimplex.δ 2 ≫ SSet.yonedaEquiv.symm t.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]
  obtain ⟨c, hc, _⟩ := he 1 a b j hj hja sq
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective c
  have hs (i : Fin 4) (hi : i ≠ 0) :
      E.δ i s = if i = 3 then t.simplex else r.simplex := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← horn.ι_ι 0 i hi, Category.assoc, hc]
    exact ha _ _
  have h₁ : E.δ 1 s = r.simplex := hs 1 (by decide)
  have h₂ : E.δ 2 s = r.simplex := hs 2 (by decide)
  have h₃ : E.δ 3 s = t.simplex := hs 3 (by decide)
  have d (i : Fin 3) : E.δ i (E.δ 0 s) = E.δ 0 (E.δ i.succ s) :=
    (E.δ_comp_δ_apply (i := 0) (Fin.zero_le i) s).symm
  have k : Edge.CompStruct u (.id y) (.id y) :=
    .mk (E.δ 0 s) ((d 2).trans ((congrArg (E.δ 0) h₃).trans t.d₀))
      ((d 0).trans ((congrArg (E.δ 0) h₁).trans r.d₀))
      ((d 1).trans ((congrArg (E.δ 0) h₂).trans r.d₀))
  simpa only [homMk_id, Category.comp_id] using homMk_comp_homMk k

end

variable {C : Type u} [Category.{v} C] {E : SSet.{max w v u}} [Quasicategory E]
    (p : E ⟶ SSet.uliftFunctor.{w}.obj (nerve C))
    {x y z : E _⦋0⦌} {e : E.Edge x y}

/-- Over a lifted nerve, a cocartesian edge in a quasicategory divides
every arrow with the same source and the same projection. The factor
projects to the identity at the projected target of the edge. -/
public theorem factor_over_identity (he : IsCocartesianEdge p e.edge)
    (d : mk x ⟶ mk z)
    (h : ComposableArrows.mk₁ ((baseFunctor p).map (homMk e)) =
      ComposableArrows.mk₁ ((baseFunctor p).map d)) :
    ∃ l : mk y ⟶ mk z, ComposableArrows.mk₁ ((baseFunctor p).map l) =
      ComposableArrows.mk₁ (𝟙 ((baseFunctor p).obj (mk y))) ∧ homMk e ≫ l = d := by
  obtain ⟨a, rfl⟩ := exists_edge d
  rw [baseFunctor_mk₁, baseFunctor_mk₁] at h
  obtain ⟨l, hl, ⟨t⟩⟩ := factor_triangle he a (ULift.ext h)
  refine ⟨homMk l, ?_, homMk_comp_homMk t⟩
  rw [← (baseFunctor p).map_id, ← homMk_id, baseFunctor_mk₁, baseFunctor_mk₁]
  exact congrArg ULift.down (hl.trans (σ_naturality_apply p 0 y).symm)

/-- A vertical endomorphism fixing a cocartesian arrow into its source
is the identity in the homotopy category of a quasicategory over a lifted nerve. -/
public theorem cancel_endomorphism (he : IsCocartesianEdge p e.edge)
    (u : mk y ⟶ mk y) (hu : (baseFunctor p).map u = 𝟙 _)
    (h : homMk e ≫ u = homMk e) : u = 𝟙 _ := by
  obtain ⟨a, rfl⟩ := exists_edge u
  obtain ⟨t⟩ := exists_triangle h
  apply end_triangle he t
  let r := Edge.CompStruct.compId e
  have ha : p.app _ a.edge = p.app _ (Edge.id y).edge := by
    apply ULift.ext
    rw [← baseFunctor_mk₁, ← baseFunctor_mk₁, hu, homMk_id, (baseFunctor p).map_id]
  have h₂ : (nerve C).δ 2 (p.app _ t.simplex).down = (nerve C).δ 2 (p.app _ r.simplex).down :=
    congrArg ULift.down (show (SSet.uliftFunctor.{w}.obj (nerve C)).δ 2 (p.app _ t.simplex) =
      (SSet.uliftFunctor.{w}.obj (nerve C)).δ 2 (p.app _ r.simplex) by
        rw [← δ_naturality_apply, ← δ_naturality_apply, t.d₂, r.d₂])
  have h₀ : (nerve C).δ 0 (p.app _ t.simplex).down = (nerve C).δ 0 (p.app _ r.simplex).down :=
    congrArg ULift.down (show (SSet.uliftFunctor.{w}.obj (nerve C)).δ 0 (p.app _ t.simplex) =
      (SSet.uliftFunctor.{w}.obj (nerve C)).δ 0 (p.app _ r.simplex) by
        rw [← δ_naturality_apply, ← δ_naturality_apply, t.d₀, r.d₀, ha])
  exact ULift.ext (ComposableArrows.ext₂_of_arrow
    (congrArg ComposableArrows.arrowEquiv h₂) (congrArg ComposableArrows.arrowEquiv h₀))

end MathlibExt.AlgebraicTopology.NerveLocalization
