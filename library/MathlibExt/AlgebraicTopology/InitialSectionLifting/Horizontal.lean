/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.InitialNerveHornPairs.ProductHorn
public import MathlibExt.AlgebraicTopology.InitialNerveHornPairs.Triangle

/-!
# Horizontal edges of a relative horn filler

Over a lifted ordinary nerve, cocartesianness on a zero horn and
on the first edge implies cocartesianness on all edges. Only the
missing side of a triangle needs cancellation.
-/

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u v w

namespace MathlibExt.AlgebraicTopology.InitialSectionLifting

open CategoricalCocartesianSections

/-- A family of maps is horizontal-cocartesian if its restriction at
each parameter vertex sends every edge to a cocartesian edge. -/
@[expose] public def Horizontal {A E B T : SSet.{u}} (p : E ⟶ B) (a : A ⊗ T ⟶ E) : Prop :=
  ∀ (r : T _⦋0⦌) (e : A _⦋1⦌), IsCocartesianEdge p (a.app _ (e, T.σ 0 r))

private lemma missing_side (e : (Δ[2] : SSet.{u}) _⦋1⦌) (h : e ∉ Λ[2, 0].obj _) :
    e = stdSimplex.objEquiv.symm (SimplexCategory.δ 0) := by
  rw [mem_horn_iff_notMem_range] at h
  push Not at h
  obtain ⟨i, hi⟩ := h 1 (by decide)
  obtain ⟨j, hj⟩ := h 2 (by decide)
  have hij : i < j := lt_of_not_ge fun hji ↦ by
    have hm : e j ≤ e i := (stdSimplex.asOrderHom e).monotone hji
    rw [hi, hj] at hm
    exact absurd hm (by decide)
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  ext k : 2
  fin_cases k
  · exact congrArg Fin.val hi
  · exact congrArg Fin.val hj

variable {C : Type u} [Category.{v} C] {E T : SSet.{max w v u}}
    (p : E ⟶ SSet.uliftFunctor.{w}.obj (nerve C))

/-- For a map from a quasicategory to a lifted ordinary nerve,
if the generating edge of a map from the standard one-simplex is
cocartesian, every edge of that simplex maps to a cocartesian edge. -/
public lemma on_edge [Quasicategory E] (a : Δ[1] ⟶ E)
    (ha : IsCocartesianEdge p (a.app _ (front 0))) (e : (Δ[1] : SSet.{max w v u}) _⦋1⦌) :
    IsCocartesianEdge p (a.app _ e) := by
  have hm : e 0 ≤ e 1 := (stdSimplex.asOrderHom e).monotone (by decide)
  rcases hm.eq_or_lt with h | h
  · have he : e = (Δ[1] : SSet.{max w v u}).σ 0 (stdSimplex.obj₀Equiv.symm (e 0)) := by
      ext i : 2
      fin_cases i
      · rfl
      · exact congrArg Fin.val h.symm
    rw [he, σ_naturality_apply]
    exact isCocartesianEdge_identity p _
  · have he : e = front 0 := by
      have h₀₁ := (show ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 by decide) _ _ h
      ext i : 2
      fin_cases i
      · exact congrArg Fin.val h₀₁.1
      · exact congrArg Fin.val h₀₁.2
    exact he.symm ▸ ha

private lemma on_triangle [InnerFibration p] (a : Δ[2] ⟶ E)
    (ha : ∀ e ∈ Λ[2, 0].obj (op ⦋1⦌), IsCocartesianEdge p (a.app _ e))
    (e : (Δ[2] : SSet.{max w v u}) _⦋1⦌) : IsCocartesianEdge p (a.app _ e) := by
  by_cases he : e ∈ Λ[2, 0].obj _
  · exact ha _ he
  rw [missing_side e he]
  have hi (i : Fin 3) : SSet.yonedaEquiv (stdSimplex.δ i ≫ a) =
      a.app _ (stdSimplex.objEquiv.symm (SimplexCategory.δ i)) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  rw [← hi]
  apply isCocartesianEdge_cancel p a
  · rw [hi]
    exact ha _ ((objEquiv_symm_δ_mem_horn_iff _ _).mpr (by decide))
  · rw [hi]
    exact ha _ ((objEquiv_symm_δ_mem_horn_iff _ _).mpr (by decide))

/-- For an inner fibration from a quasicategory to a lifted ordinary nerve,
a family on a positive-dimensional simplex is cocartesian at all parameter
vertices if this holds on the zero horn and on the first edge. -/
public lemma horizontal_of_horn [Quasicategory E] [InnerFibration p]
    {m : ℕ} (a : Δ[m + 1] ⊗ T ⟶ E)
    (ha : Horizontal p (Λ[m + 1, 0].ι ▷ T ≫ a))
    (hf : ∀ r : T _⦋0⦌, IsCocartesianEdge p (a.app _ (front m, T.σ 0 r))) :
    Horizontal p a := by
  intro r e
  let b := CartesianMonoidalCategory.lift (𝟙 (Δ[m + 1] : SSet.{max w v u})) (SSet.const r) ≫ a
  have hσ : T.σ 0 r = T.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op r := by
    unfold SimplicialObject.σ
    rw [Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const _ _ 0)]
  rw [hσ]
  change IsCocartesianEdge p (b.app _ e)
  have hb (s : (Δ[m + 1] : SSet.{max w v u}) _⦋1⦌) (hs : s ∈ Λ[m + 1, 0].obj _) :
      IsCocartesianEdge p (b.app _ s) := by
    have h := ha r ⟨s, hs⟩
    erw [hσ] at h
    exact h
  rcases m with _ | (_ | m)
  · have h := hf r
    rw [hσ] at h
    exact on_edge p b h e
  · exact on_triangle p b hb e
  · exact hb e (by rw [horn_obj_eq_univ _ 1]; trivial)

end MathlibExt.AlgebraicTopology.InitialSectionLifting
