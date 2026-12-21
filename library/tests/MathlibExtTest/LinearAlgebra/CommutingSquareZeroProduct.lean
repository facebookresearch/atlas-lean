/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.CommutingSquareZeroProduct
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Constructions

open Module LinearMap

namespace CommutingSquareZeroTest

private abbrev Fact {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : End K V) :=
  ∃ B C : End K V, B ^ 2 = 0 ∧ C ^ 2 = 0 ∧ Commute B C ∧ B * C = T

variable {K : Type*} [Field K] {n : ℕ}

private def entry (K : Type*) [Field K] (i j : Fin n) : End K (Fin n → K) :=
  (LinearMap.proj j).smulRight (Pi.single i (1 : K))

private lemma entry_apply (i j : Fin n) (x : Fin n → K) : entry K i j x = x j • Pi.single i 1 :=
  rfl

private lemma entry_rank (i j : Fin n) : finrank K (range (entry K i j)) = 1 := by
  have hs : Function.Surjective (LinearMap.proj j : (Fin n → K) →ₗ[K] K) :=
    fun x => ⟨fun _ => x, rfl⟩
  rw [entry, range_smulRight_apply_of_surjective hs, finrank_span_singleton]
  intro h
  have := congrFun h i
  simp at this

private lemma entry_sq (i j : Fin n) (h : i ≠ j) : (entry K i j) ^ 2 = 0 := by
  rw [pow_two]; apply LinearMap.ext; intro x
  change entry K i j (entry K i j x) = 0
  simp [entry_apply, Pi.single_eq_of_ne h.symm]

-- The examples in §2, Example 2.1 of Kokol Bukovšek et al. distinguish dimension three from four.
example : ¬ Fact (entry (ZMod 2) (0 : Fin 3) 2) := by
  intro h
  have hd := ((entry (ZMod 2) (0 : Fin 3) 2).exists_commuting_squareZero_product_iff.mp h).2
  simp [entry_rank] at hd

-- A noncommuting pair of square-zero factors still produces the same three-dimensional target.
example : let B := entry (ZMod 2) (0 : Fin 3) 1; let C := entry (ZMod 2) (1 : Fin 3) 2
    B ^ 2 = 0 ∧ C ^ 2 = 0 ∧ B * C = entry (ZMod 2) (0 : Fin 3) 2 ∧ ¬ Commute B C := by
  dsimp only
  refine ⟨entry_sq _ _ (by decide), entry_sq _ _ (by decide), ?_, ?_⟩
  · apply LinearMap.ext; intro x; simp [mul_apply_eq_comp, entry_apply]
  · intro hc
    have h := congrFun (LinearMap.congr_fun hc.eq (Pi.single (2 : Fin 3) (1 : ZMod 2))) 0
    simp [mul_apply_eq_comp, entry_apply] at h

example : Fact (entry (ZMod 2) (0 : Fin 4) 3) := by
  apply (entry (ZMod 2) (0 : Fin 4) 3).exists_commuting_squareZero_product_iff.mpr
  exact ⟨entry_sq _ _ (by decide), by simp [entry_rank]⟩

-- Any actual commuting factorization of a rank-one target in dimension six splits off
-- a four-dimensional block, leaving a two-dimensional invariant subspace killed by the product.
example (B C : End ℚ (Fin 6 → ℚ)) (hB : B ^ 2 = 0) (hC : C ^ 2 = 0) (hBC : Commute B C)
    (hp : B * C = entry ℚ (0 : Fin 6) 5) :
    ∃ Z : Submodule ℚ (Fin 6 → ℚ), finrank ℚ Z = 2 ∧
      ∀ z ∈ Z, B z ∈ Z ∧ C z ∈ Z ∧ entry ℚ (0 : Fin 6) 5 z = 0 := by
  obtain ⟨Z, e, _, hz, _, _, _⟩ := B.exists_regular_summand_of_commuting_squareZero C hB hC hBC
  have hd := e.finrank_eq
  have hr : finrank ℚ (range (B * C)) = 1 := hp ▸ entry_rank _ _
  simp only [finrank_prod, finrank_pi, Fintype.card_fin] at hd
  exact ⟨Z, by omega, hp ▸ hz⟩

-- Dimension and rank zero include the empty space.
example : Fact (0 : End ℚ (Fin 0 → ℚ)) := by
  apply (0 : End ℚ (Fin 0 → ℚ)).exists_commuting_squareZero_product_iff.mpr
  simp

end CommutingSquareZeroTest
