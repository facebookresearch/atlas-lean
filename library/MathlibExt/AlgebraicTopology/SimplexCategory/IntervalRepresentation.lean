/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.AlgebraicTopology.SimplicialObject.II
public import Mathlib.Order.GaloisConnection.Defs

/-!
# The contravariant interval representation as a left adjoint

Mathlib's `SimplexCategory.II` is the interval action: it sends `⦋n⦌` to `⦋n + 1⦌`, faces to
degeneracies and degeneracies to faces. Extend a simplex operator by a new top element. The
interval action on levels is the finite-order left adjoint of this extension. The adjunction
recovers the original simplex operator, so the functor `II.leftOp` is faithful.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace SimplexCategory.IntervalRepresentation

variable {Δ Δ' Δ'' : SimplexCategory}

/-- The original operator extended by the new, distinct top level. -/
def extendTop (f : Δ ⟶ Δ') : Fin (Δ.len + 2) →o Fin (Δ'.len + 2) where
  toFun k := if h : k = Fin.last (Δ.len + 1) then Fin.last (Δ'.len + 1)
    else (f.toOrderHom (k.castPred h)).castSucc
  monotone' := by
    intro k l hkl
    by_cases hl : l = Fin.last (Δ.len + 1)
    · simp only [hl, dite_true]
      exact Fin.le_last _
    · have hk : k ≠ Fin.last (Δ.len + 1) := by
        intro hk
        have h0 := hkl
        rw [hk] at h0
        exact hl (le_antisymm (Fin.le_last l) h0)
      simp only [dite_eq_right hk, dite_eq_right hl]
      exact Fin.castSucc_le_castSucc_iff.mpr (f.toOrderHom.monotone hkl)

/-- Each original level has its original operator image. -/
theorem extendTop_castSucc (f : Δ ⟶ Δ') (k : Fin (Δ.len + 1)) :
    extendTop f k.castSucc = (f.toOrderHom k).castSucc := by
  simp [extendTop]

/-- The added top level is preserved literally. -/
theorem extendTop_last (f : Δ ⟶ Δ') :
    extendTop f (Fin.last (Δ.len + 1)) = Fin.last (Δ'.len + 1) := by
  simp [extendTop]

/-- Original identity operators remain the entire extended identity. -/
theorem extendTop_id : extendTop (𝟙 Δ) = OrderHom.id := by
  apply OrderHom.ext
  funext k
  by_cases hk : k = Fin.last (Δ.len + 1)
  · simp [hk, extendTop_last]
  · simp [extendTop, hk]

/-- Original operator composition remains the entire extended composition. -/
theorem extendTop_comp (f : Δ ⟶ Δ') (g : Δ' ⟶ Δ'') :
    extendTop (f ≫ g) = (extendTop g).comp (extendTop f) := by
  apply OrderHom.ext
  funext k
  by_cases hk : k = Fin.last (Δ.len + 1)
  · simp [hk, extendTop_last]
  · obtain ⟨k', rfl⟩ := k.eq_castSucc_of_ne_last hk
    change extendTop (f ≫ g) k'.castSucc = extendTop g (extendTop f k'.castSucc)
    rw [extendTop_castSucc, extendTop_castSucc, extendTop_castSucc]
    rfl

/-- Mathlib's interval action `II.map'`, which sends a target level to the first extended source
level whose image is at least that level, is the left adjoint of the extended operator. -/
theorem left_gc (f : Δ ⟶ Δ') :
    GaloisConnection (II.map' f.toOrderHom) (extendTop f) := by
  have mem (j : Fin (Δ'.len + 2)) (k : Fin (Δ.len + 2)) :
      k ∈ II.finset f.toOrderHom j ↔ j ≤ extendTop f k := by
    obtain ⟨k, rfl⟩ | rfl := k.eq_castSucc_or_eq_last
    · rw [II.castSucc_mem_finset_iff, extendTop_castSucc]
    · simp only [II.last_mem_finset, extendTop_last, Fin.le_last]
  intro j k
  constructor
  · intro h
    exact ((mem j _).mp (Finset.min'_mem _ (II.nonempty_finset _ _))).trans
      ((extendTop f).monotone h)
  · intro h
    exact Finset.min'_le _ k ((mem j k).mpr h)

/-- The interval action recovers each original operator. -/
theorem map_injective : Function.Injective fun f : Δ ⟶ Δ' => (II.map f).unop := by
  intro f g h
  apply Hom.ext
  apply OrderHom.ext
  funext k
  have he : extendTop f k.castSucc = extendTop g k.castSucc :=
    (left_gc f).u_unique (left_gc g) (fun j => congrArg (fun q => q.toOrderHom j) h)
  rw [extendTop_castSucc, extendTop_castSucc] at he
  exact Fin.castSucc_injective _ he

instance : (II.leftOp : SimplexCategoryᵒᵖ ⥤ SimplexCategory).Faithful where
  map_injective := by
    intro Δ Δ' f g h
    exact Quiver.Hom.unop_inj (map_injective h)

/-- Extending an original face skips the same level before the distinct new top. -/
theorem extendTop_delta {n : ℕ} (i : Fin (n + 2)) :
    extendTop (δ i) = (Fin.succAboveOrderEmb i.castSucc).toOrderHom := by
  apply OrderHom.ext
  funext k
  by_cases hk : k = Fin.last (n + 1)
  · subst k
    rw [extendTop_last]
    change Fin.last (n + 2) = i.castSucc.succAbove (Fin.last (n + 1))
    rw [Fin.succAbove_castSucc_of_le _ _ (Fin.le_last i)]
    rfl
  · obtain ⟨k', rfl⟩ := k.eq_castSucc_of_ne_last hk
    rw [extendTop_castSucc]
    exact Fin.castSucc_succAbove_castSucc.symm

/-- Extending an original degeneracy coalesces the same adjacent levels. -/
theorem extendTop_sigma {n : ℕ} (i : Fin (n + 1)) :
    extendTop (σ i) = i.castSucc.predAboveOrderHom := by
  apply OrderHom.ext
  funext k
  by_cases hk : k = Fin.last (n + 2)
  · subst k
    rw [extendTop_last]
    exact Fin.predAbove_right_last.symm
  · obtain ⟨k', rfl⟩ := k.eq_castSucc_of_ne_last hk
    rw [extendTop_castSucc]
    exact (Fin.castSucc_predAbove_castSucc i k').symm

end SimplexCategory.IntervalRepresentation
