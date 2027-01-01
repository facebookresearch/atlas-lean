/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.InitialNerveHornPairs.IdentityHorn
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import MathlibExt.AlgebraicTopology.SimplicialSet.StdSimplexCompat

/-!
# Initial edges over an ordinary nerve

In the nerve of a category a simplex starting with an identity is
determined by the face omitting vertex one. Consequently the absolute
identity-horn filler is automatically relative to an ordinary nerve.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

universe v u w

namespace MathlibExt.AlgebraicTopology.CategoricalCocartesianSections

open QuasicategoricalModels

variable {C : Type u} [Category.{v} C] {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
private lemma front_precomp (F : ComposableArrows C n) {x : C} (f : x ⟶ F.left) :
    (nerve C).map (edgeInclusion (0 : Fin (n + 2)) 1 (Fin.zero_le _)).op (F.precomp f) =
      ComposableArrows.mk₁ f := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma precomp_of_identity (F : ComposableArrows C n) {x y : C}
    (f : x ⟶ F.left) (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ (𝟙 y)) :
    F.precomp f = (nerve C).σ 0 F := by
  have hx : x = y := Functor.congr_obj h 0
  have hy : F.left = y := Functor.congr_obj h 1
  subst y
  subst x
  have hf : f = 𝟙 F.left := by
    rw [← Arrow.mk_inj]
    exact congrArg (fun g : ComposableArrows C 1 => Arrow.mk (g.map' 0 1)) h
  subst f
  refine ComposableArrows.ext_succ rfl ?_ ?_
  · change F = (nerve C).δ (Fin.castSucc (0 : Fin (n + 1))) ((nerve C).σ 0 F)
    exact (ConcreteCategory.congr_hom ((nerve C).δ_comp_σ_self (i := 0)) F).symm
  · simp only [ComposableArrows.precomp_δ₀, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact (F.map_id 0).symm

private lemma identity_front {F : ComposableArrows C (n + 2)} {y : ComposableArrows C 0}
    (h : (nerve C).map (edgeInclusion (0 : Fin (n + 3)) 1 (Fin.zero_le _)).op F =
      (nerve C).σ 0 y) :
    F = (nerve C).σ 0 ((nerve C).δ 1 F) := by
  obtain ⟨F, x, f, rfl⟩ := ComposableArrows.precomp_surjective F
  obtain ⟨y, rfl⟩ := (nerveEquiv (C := C)).symm.surjective y
  change _ = (nerve C).σ 0 (ComposableArrows.mk₀ y) at h
  rw [front_precomp, nerve.σ₀_mk₀_eq] at h
  rw [precomp_of_identity F f h]
  have e : (nerve C).δ 1 ((nerve C).σ 0 F) = F := by
    exact ConcreteCategory.congr_hom ((nerve C).δ_comp_σ_succ (i := (0 : Fin (n + 2)))) F
  rw [e]

private lemma determined_by_facet
    (b : Δ[n + 2] ⟶ (SSet.uliftFunctor.{w}).obj (nerve C))
    (y : ((SSet.uliftFunctor.{w}).obj (nerve C)) _⦋0⦌)
    (h : firstEdge n ≫ b = SSet.const y) :
    b = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ b := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_σ_comp, stdSimplex.yonedaEquiv_δ_comp]
  have h' := congrArg yonedaEquiv h
  rw [firstEdge, ← SSet.yonedaEquiv_naturality, ← SSet.σ_zero_eq_yonedaEquiv_const] at h'
  exact congrArg ULift.up (identity_front (F := (yonedaEquiv b).down)
    (y := y.down) (congrArg ULift.down h'))

/-- Every degenerate edge of a quasicategory is cocartesian for any map
to the universe lift of the nerve of an ordinary category. -/
public theorem isCocartesianEdge_identity
    {E : SSet.{max w v u}} [Quasicategory E]
    (p : E ⟶ (SSet.uliftFunctor.{w}).obj (nerve C)) (x : E _⦋0⦌) :
    IsCocartesianEdge p (E.σ 0 x) := by
  intro m a b j hj he hp
  rw [SSet.σ_zero_eq_yonedaEquiv_const, Equiv.symm_apply_apply] at he
  obtain ⟨f, hf⟩ := fill_identity_horn a j hj x he
  refine ⟨f, hf, ?_⟩
  have h₁ : firstEdge m ≫ f ≫ p = SSet.const (p.app _ x) := by
    rw [← hj, Category.assoc, ← Category.assoc Λ[m + 2, 0].ι, hf, ← Category.assoc, he,
      const_comp]
  have h₂ : firstEdge m ≫ b = SSet.const (p.app _ x) := by
    rw [← hj, Category.assoc, ← hp, ← Category.assoc, he, const_comp]
  have h₃ : stdSimplex.δ 1 ≫ f ≫ p = stdSimplex.δ 1 ≫ b := by
    rw [← horn.ι_ι 0 1 (by simp), Category.assoc, Category.assoc,
      ← Category.assoc Λ[m + 2, 0].ι, hf, hp]
  exact (determined_by_facet _ _ h₁).trans <| (congrArg (stdSimplex.σ 0 ≫ ·) h₃).trans
    (determined_by_facet _ _ h₂).symm

/-- Inclusion of vertices 0, 1 and 2 into a standard simplex of dimension
at least three. -/
@[expose] public def firstTriangle (n : ℕ) : (Δ[2] : SSet.{u}) ⟶ Δ[n + 3] :=
  stdSimplex.map (SimplexCategory.Hom.mk <| show Fin 3 →o Fin (n + 4) from
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => h⟩)

/-- In a universe lift of an ordinary nerve a simplex of dimension at
least two and a triangle ending with its first edge extend to a simplex
with the prescribed zeroth face and first triangle. -/
public lemma prepend_triangle (b : Δ[n + 2] ⟶ (SSet.uliftFunctor.{w}).obj (nerve C))
    (t : Δ[2] ⟶ (SSet.uliftFunctor.{w}).obj (nerve C))
    (h : stdSimplex.δ 0 ≫ t = firstEdge n ≫ b) :
    ∃ f : Δ[n + 3] ⟶ (SSet.uliftFunctor.{w}).obj (nerve C),
      stdSimplex.δ 0 ≫ f = b ∧ firstTriangle n ≫ f = t := by
  let F : ComposableArrows C (n + 2) := (SSet.yonedaEquiv b).down
  let T : ComposableArrows C 2 := (SSet.yonedaEquiv t).down
  have h' := congrArg yonedaEquiv h
  rw [stdSimplex.yonedaEquiv_δ_comp, firstEdge, ← SSet.yonedaEquiv_naturality] at h'
  have ht : (nerve C).δ 0 T =
      (nerve C).map (edgeInclusion (0 : Fin (n + 3)) 1 (Fin.zero_le _)).op F :=
    congrArg ULift.down h'
  have h₁ : T.obj' 1 = F.left := Functor.congr_obj ht 0
  let a := T.map' 0 1 ≫ eqToHom h₁
  refine ⟨SSet.yonedaEquiv.symm (ULift.up (F.precomp a)), ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    erw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  · apply SSet.yonedaEquiv.injective
    erw [firstTriangle, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    apply ULift.ext
    apply ComposableArrows.ext₂_of_arrow
    · change Arrow.mk (T.map' 0 1 ≫ eqToHom h₁) = Arrow.mk (T.map' 0 1)
      simp
    · exact congrArg (fun s : ComposableArrows C 1 => Arrow.mk (s.map' 0 1)) ht.symm

end MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
