/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ZeroDensityCycleLengths
import MathlibExt.Combinatorics.SimpleGraph.Circumference

/-!
# Tests for unavoidable cycle lengths

Read the conclusion through `SimpleGraph.cycleLengths`. The restriction to large orders
matters: at order zero the edge inequality is automatic but there is no cycle.
-/

open MathlibExt.GraphTheory.ZeroDensityCycleLengthsErdosProblem72Wanted
open Filter SimpleGraph

namespace MathlibExtTest.GraphTheory.ZeroDensityCycleLengths

private theorem avoidance_bound : ∃ A : Set ℕ, A.HasDensity 0 ∧ ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), Disjoint G.cycleLengths A →
      2 * (G.edgeSet.ncard : ℝ) < c * n := by
  obtain ⟨A, sparse, c, pos, forces⟩ := zeroDensityUnavoidableCycleLengths_holds
  refine ⟨A, sparse, c, pos, ?_⟩
  filter_upwards [forces] with n hn
  intro G disj
  apply lt_of_not_ge
  intro dense
  obtain ⟨v, p, hp, len⟩ := hn G dense
  exact Set.disjoint_left.mp disj (mem_cycleLengths.mpr ⟨v, p, hp, rfl⟩) len

private theorem empty_graph (A : Set ℕ) (c : ℝ) (G : SimpleGraph (Fin 0)) :
    c * (0 : ℕ) ≤ 2 * (G.edgeSet.ncard : ℝ) ∧ Disjoint G.cycleLengths A := by
  refine ⟨by simp, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨v, _⟩
  exact Fin.elim0 v

end MathlibExtTest.GraphTheory.ZeroDensityCycleLengths
