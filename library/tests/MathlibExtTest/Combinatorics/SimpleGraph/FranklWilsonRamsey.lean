/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.SimpleGraph.FranklWilsonRamsey

/-!
# Tests for Frankl–Wilson explicit Ramsey graphs

For `p = 2` the vertices are the `3`-element subsets of `Fin 8`, adjacent when they meet in an odd
number of points; the theorem bounds cliques and independent sets by `8`, gives `56` vertices and
a `9`-Ramsey graph on `Fin 56`, and the growth bound holds with an explicit constant.
-/

namespace MetaMathlibExt.FranklWilsonRamsey.Test

open MetaMathlibExt.FranklWilsonRamsey WantedExt.TheoryOfComputation.KRamseyGraphsWanted

/-- Two `3`-subsets of `Fin 8` meeting in one point are adjacent for `p = 2`. -/
example : (franklWilsonGraph 2 Nat.prime_two).Adj ⟨{0, 1, 2}, rfl⟩ ⟨{0, 3, 4}, rfl⟩ := by
  refine ⟨fun h => ?_, ?_⟩
  · have := congrArg (fun A => (3 : Fin 8) ∈ A.1) h
    simp at this
  · decide

/-- Two `3`-subsets of `Fin 8` meeting in two points are not adjacent for `p = 2`. -/
example : ¬ (franklWilsonGraph 2 Nat.prime_two).Adj ⟨{0, 1, 2}, rfl⟩ ⟨{0, 1, 3}, rfl⟩ := by
  rintro ⟨-, h⟩
  revert h
  decide

/-- For `p = 2`, cliques have at most `8 = (2 ^ 3).choose 1` vertices. -/
example (s : Finset {A : Finset (Fin (2 ^ 3)) // A.card = 2 ^ 2 - 1})
    (hs : (franklWilsonGraph 2 Nat.prime_two).IsClique (s : Set _)) : s.card ≤ 8 :=
  (franklWilsonGraph_ramsey.1 2 Nat.prime_two).1 s hs

/-- For `p = 2`, independent sets have at most `8` vertices. -/
example (s : Finset {A : Finset (Fin (2 ^ 3)) // A.card = 2 ^ 2 - 1})
    (hs : (franklWilsonGraph 2 Nat.prime_two).IsIndepSet (s : Set _)) : s.card ≤ 8 :=
  (franklWilsonGraph_ramsey.1 2 Nat.prime_two).2.1 s hs

/-- For `p = 2` the graph has `56 = (2 ^ 3).choose 3` vertices. -/
example : Fintype.card {A : Finset (Fin (2 ^ 3)) // A.card = 2 ^ 2 - 1} = 56 :=
  (franklWilsonGraph_ramsey.1 2 Nat.prime_two).2.2.1

/-- The `K`-Ramsey conclusion is not vacuous: a bijection with `Fin 56` exists, so a `9`-Ramsey
graph on `Fin 56` exists. -/
example : Nonempty (kRamseyGraph 56 9 false).1 := by
  have h := (franklWilsonGraph_ramsey.1 2 Nat.prime_two).2.2
  obtain ⟨G, -⟩ := h.2 (Fintype.equivFinOfCardEq h.1)
  exact ⟨G⟩

/-- The growth bound holds with the constant `9` used in the proof. -/
example (p : ℕ) (hp : p.Prime) :
    Real.log (((p ^ 3).choose (p - 1) + 1 : ℕ) : ℝ) ≤
      9 * Real.sqrt (Real.log (((p ^ 3).choose (p ^ 2 - 1) : ℕ) : ℝ) *
        Real.log (Real.log (((p ^ 3).choose (p ^ 2 - 1) : ℕ) : ℝ))) :=
  log_bound hp

end MetaMathlibExt.FranklWilsonRamsey.Test
