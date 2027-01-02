/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGSourceMore.CochainToSSet
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import MathlibExt.CategoryTheory.DGSourceMore.CochainToSSetFibration
import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject

/-!
# Edges in the simplicial set of a cochain complex

Let `f` and `g` be morphisms of cochain complexes of modules from `K` to `L`, such that `g z - f z`
is a coboundary for every `z` of degree zero. Then the images by `f` and `g` of a vertex of the
simplicial set of `K` are connected by an edge in the simplicial set of `L`
(`MathlibExt.DGSource.nonempty_edge_cochainToSSet`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory CategoryTheory.Limits Opposite SimplicialObject Simplicial
open AlgebraicTopology.DoldKan ComplexShape HomologicalComplex

universe u

namespace MathlibExt.DGSource

variable {k : Type u} [CommRing k]

private lemma Γ₀_ι_zero_naturality {K L : ChainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L) :
    (Γ₀.splitting K).ι 0 ≫ (Γ₀.map f).app (op ⦋0⦌) = f.f 0 ≫ (Γ₀.splitting L).ι 0 :=
  (Γ₀'.map f).comm 0

private lemma exists_edge_Γ₀ (K : ChainComplex (ModuleCat.{u} k) ℕ) (x y : K.X 0)
    (b : K.X 1) (hb : K.d 1 0 b = y - x) :
    ∃ e : (Γ₀.obj K).obj (op ⦋1⦌),
      (Γ₀.obj K).δ 1 e = (Γ₀.splitting K).ι 0 x ∧
      (Γ₀.obj K).δ 0 e = (Γ₀.splitting K).ι 0 y := by
  have h₀ := Γ₀.Obj.mapMono_on_summand_id K (SimplexCategory.δ (0 : Fin 2))
  have h₁ := Γ₀.Obj.mapMono_on_summand_id K (SimplexCategory.δ (1 : Fin 2))
  rw [Splitting.cofan_inj_id, Splitting.cofan_inj_id, Γ₀.Obj.Termwise.mapMono_δ₀] at h₀
  rw [Splitting.cofan_inj_id, Splitting.cofan_inj_id,
    Γ₀.Obj.Termwise.mapMono_eq_zero _ _ (by intro h; cases h) (by rw [Isδ₀.iff]; decide),
    zero_comp] at h₁
  let p := (Γ₀.splitting K).ι 0 x
  have s₁ : (Γ₀.obj K).σ (0 : Fin 1) ≫ (Γ₀.obj K).δ 1 = 𝟙 _ :=
    SimplicialObject.δ_comp_σ_succ' _ rfl
  have s₀ : (Γ₀.obj K).σ (0 : Fin 1) ≫ (Γ₀.obj K).δ 0 = 𝟙 _ :=
    SimplicialObject.δ_comp_σ_self' _ rfl
  have d₁ : (Γ₀.obj K).δ 1 ((Γ₀.splitting K).ι 1 b) = 0 :=
    ConcreteCategory.congr_hom h₁ b
  have d₀ : (Γ₀.obj K).δ 0 ((Γ₀.splitting K).ι 1 b) = (Γ₀.splitting K).ι 0 (K.d 1 0 b) :=
    ConcreteCategory.congr_hom h₀ b
  refine ⟨(Γ₀.obj K).σ 0 p + (Γ₀.splitting K).ι 1 b, ?_, ?_⟩
  · rw [map_add, ← ConcreteCategory.comp_apply, s₁, d₁, add_zero]; rfl
  · rw [map_add, ← ConcreteCategory.comp_apply, s₀, d₀, hb, map_sub]
    exact add_sub_cancel _ _

private lemma exists_truncLE'_d_eq {K L : CochainComplex (ModuleCat.{u} k) ℤ}
    (f g : K ⟶ L) (h : ∀ z : K.X 0, ∃ b : L.X (-1), L.d (-1) 0 b = g.f 0 z - f.f 0 z)
    (x : (K.truncLE' embeddingDownNat).X 0) :
    ∃ b : (L.truncLE' embeddingDownNat).X 1,
      (L.truncLE' embeddingDownNat).d 1 0 b =
        (truncLE'Map g embeddingDownNat).f 0 x - (truncLE'Map f embeddingDownNat).f 0 x := by
  have := isIso_truncLE'ToX L 1 Nat.one_pos
  obtain ⟨b, hb⟩ := h (K.truncLE'ToX 0 x)
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective (L.truncLE'ToX 1)).mp inferInstance b
  refine ⟨c, (ModuleCat.mono_iff_injective (L.truncLE'ToX 0)).mp inferInstance ?_⟩
  rw [map_sub, ← ConcreteCategory.comp_apply, ← CochainComplex.truncLE'ToX_d_succ,
    ConcreteCategory.comp_apply, hc, ← ConcreteCategory.comp_apply,
    CochainComplex.truncLE'Map_f_truncLE'ToX, ← ConcreteCategory.comp_apply _ _ x,
    CochainComplex.truncLE'Map_f_truncLE'ToX]
  exact hb

/- Let `f g : K ⟶ L` be morphisms of cochain complexes such that `g z - f z` is a coboundary for
every `z` of degree zero. Then there is an edge from `f z` to `g z` in the simplicial set of `L`,
for every vertex `z` of the simplicial set of `K`. -/
theorem nonempty_edge_cochainToSSet {K L : CochainComplex (ModuleCat.{u} k) ℤ}
    (f g : K ⟶ L) (h : ∀ z : K.X 0, ∃ b : L.X (-1), L.d (-1) 0 b = g.f 0 z - f.f 0 z)
    (z : ((cochainToSSet k).obj K) _⦋0⦌) :
    Nonempty (((cochainToSSet k).obj L).Edge
      (((cochainToSSet k).map f).app _ z) (((cochainToSSet k).map g).app _ z)) := by
  revert z
  rw [cochainToSSet_eq]
  intro z
  let A := K.truncLE' embeddingDownNat
  let B := L.truncLE' embeddingDownNat
  let f' := truncLE'Map f embeddingDownNat
  let g' := truncLE'Map g embeddingDownNat
  change (Γ₀.obj A).obj (op ⦋0⦌) at z
  change Nonempty (SSet.Edge (X := Γ₀.obj B ⋙ forget (ModuleCat.{u} k))
    ((Γ₀.map f').app _ z) ((Γ₀.map g').app _ z))
  obtain ⟨x, rfl⟩ := (Γ₀_ι_zero_bijective A).2 z
  obtain ⟨b, hb⟩ := exists_truncLE'_d_eq f g h x
  obtain ⟨e, he₁, he₀⟩ := exists_edge_Γ₀ B (f'.f 0 x) (g'.f 0 x) b hb
  exact ⟨⟨e, he₁.trans (ConcreteCategory.congr_hom (Γ₀_ι_zero_naturality f') x).symm,
    he₀.trans (ConcreteCategory.congr_hom (Γ₀_ι_zero_naturality g') x).symm⟩⟩

end MathlibExt.DGSource
