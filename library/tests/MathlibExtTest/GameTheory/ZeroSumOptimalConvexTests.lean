/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ZeroSumOptimalConvex

open Matrix Convexity
open MathlibExt.GameTheory.ZeroSumOptimal MathlibExt.GameTheory.ZeroSumOptimalConvex

namespace MathlibExtTest.GameTheory.ZeroSumOptimalConvex

-- The midpoint of two maximin strategies is a maximin strategy.
example {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p p' r : StdSimplex ℝ (Fin m))
    (hp : IsMaximinStrategy A p) (hp' : IsMaximinStrategy A p')
    (hr : ⇑r.weights = (1 / 2 : ℝ) • ⇑p.weights + (1 / 2 : ℝ) • ⇑p'.weights) :
    IsMaximinStrategy A r :=
  (convex_maximin_and_minimax_strategies A).2.2.1 p p' r (1 / 2) (by norm_num) (by norm_num) hp
    hp' (by rw [hr]; norm_num)

-- The whole segment between the weights of two minimax strategies consists of weights of minimax
-- strategies.
example {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (q q' : StdSimplex ℝ (Fin n))
    (hq : IsMinimaxStrategy A q) (hq' : IsMinimaxStrategy A q') :
    segment ℝ ⇑q.weights ⇑q'.weights ⊆
      {w | ∃ r : StdSimplex ℝ (Fin n), IsMinimaxStrategy A r ∧ ⇑r.weights = w} :=
  (convex_maximin_and_minimax_strategies A).2.1.segment_subset ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩

-- With no columns, every strategy of the row player is maximin: the left side of the defining
-- equation is an infimum over the empty simplex, which is `0` by convention, and the right side is
-- a supremum over the row player's strategies (a nonempty set) of such zeros, hence also `0`.
example (A : Matrix (Fin 2) (Fin 0) ℝ) (p : StdSimplex ℝ (Fin 2)) : IsMaximinStrategy A p := by
  have : IsEmpty (StdSimplex ℝ (Fin 0)) :=
    ⟨fun q => by simpa [Subsingleton.elim q.weights 0] using q.total⟩
  simp only [IsMaximinStrategy, Real.iInf_of_isEmpty, Real.iSup_const_zero]

-- With no rows, the row player has no mixed strategies, and every strategy of the column player
-- is minimax.
example (A : Matrix (Fin 0) (Fin 3) ℝ) (q : StdSimplex ℝ (Fin 3)) :
    IsEmpty (StdSimplex ℝ (Fin 0)) ∧ IsMinimaxStrategy A q := by
  have h : IsEmpty (StdSimplex ℝ (Fin 0)) :=
    ⟨fun p => by simpa [Subsingleton.elim p.weights 0] using p.total⟩
  exact ⟨h, by simp only [IsMinimaxStrategy, Real.iSup_of_isEmpty, Real.iInf_const_zero]⟩

end MathlibExtTest.GameTheory.ZeroSumOptimalConvex
