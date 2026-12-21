/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.ChowGrading

namespace MathlibExt.Combinatorics.Matroid.Chow.ChowGradingTest

-- At rank two, every generator has degree one and every product of two generators vanishes.
example {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless] (hr : M.eRank = 1 + 1)
    (F G : ProperFlat M) : chowDegree M hr (x M F) = 1 ∧ x M F * x M G = 0 := by
  refine ⟨by simpa using chowDegree_flag M hr (fun _ : Fin 1 => F) (Subsingleton.strictMono _),
    ?_⟩
  simpa using list_prod_eq_zero M hr (l := [F, G]) (by simp)

-- The unit has degree zero once the rank is at least two.
example {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless] {r : ℕ}
    (hr : M.eRank = ((r + 1 : ℕ) : ℕ∞) + 1) : chowDegree M hr 1 = 0 :=
  chowDegree_eq_zero_of_ne M hr (Nat.succ_ne_zero r).symm (one_mem_gradedPiece_zero M)

-- Every graded piece of a finite matroid is found finite dimensional by instance search.
example {α : Type*} (M : Matroid α) [M.Finite] (q : ℕ) :
    FiniteDimensional ℝ (gradedPiece M q) := inferInstance

-- Above the top degree the Chow ring vanishes, and it is not the zero ring.
example {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless] {r : ℕ}
    (hr : M.eRank = r + 1) : gradedPiece M (r + 1) = ⊥ ∧ (1 : ChowRing M) ≠ 0 :=
  ⟨gradedPiece_eq_bot M hr (Nat.lt_succ_self r), one_ne_zero_of_eRank_eq M hr⟩

end MathlibExt.Combinatorics.Matroid.Chow.ChowGradingTest
