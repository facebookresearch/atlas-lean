/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NormalizedModuleTensor

/-!
# Tests for normalized tensor products of simplicial modules
-/

open CategoryTheory Opposite MonoidalCategory
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.Algebra.Homology.CofibrantBalancedTensor
open MathlibExt.AlgebraicGeometry.NormalizedModuleTensor
open scoped Simplicial TensorProduct

universe u

variable {k : Type u} [CommRing k] {A : SAlg k} (N : ShuffleAlgebraFunctor k) (P M : SMod A)

-- In degree zero there is one shuffle, and the pairing is the tensor product of the terms.
example (x : ((nzF k).obj P.X).X (-((0 : ℕ) : ℤ))) (z : ((nzF k).obj M.X).X (-((0 : ℕ) : ℤ))) :
    cf (tensorS P M).X (0 + 0) rfl ((npair (tensorP P M) N).f (-((0 + 0 : ℕ) : ℤ))
      (tmul (by simp) x z)) = cf P.X 0 rfl x ⊗ₜ[A.obj (op ⦋0⦌)] cf M.X 0 rfl z := by
  refine (cf_npair (tensorP P M) N x z).trans ?_
  have h : ∀ f : ⦋0 + 0⦌ ⟶ ⦋0⦌, f = 𝟙 ⦋0⦌ := fun f => by
    ext i : 3
    exact Subsingleton.elim (α := Fin 1) _ _
  refine (Fintype.sum_eq_single (⟨∅, rfl⟩ : Shuffle 0 0) fun s hs =>
    absurd (Subtype.ext (Finset.card_eq_zero.1 s.2)) hs).trans ?_
  rw [h (leftProjection _), h (rightProjection _)]
  have h₀ : inversions (⟨∅, rfl⟩ : Shuffle 0 0) = 0 := rfl
  rw [h₀, pow_zero, one_smul]
  change P.X.map (𝟙 _) _ ⊗ₜ M.X.map (𝟙 _) _ = _
  rw [P.X.map_id, M.X.map_id]
  rfl

-- The exchange map of the tensor square turns the pairing into the pairing in the other order.
example : npair (tensorP P P) N ≫ (nzF k).map (swapT P).map =
    (β_ ((nzF k).obj P.X) ((nzF k).obj P.X)).hom ≫ npair (tensorP P P) N := npair_swapT N P
