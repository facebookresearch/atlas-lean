/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.TwoRegularMinorForcing
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GraphTheory.TwoRegularMinorForcing

open MathlibExt.GraphTheory.TwoRegularMinorForcingWanted

open SimpleGraph

-- Equality at average degree two. A triangle minor in a square requires a contraction.
example : HasMinor (cycleGraph 4) (cycleGraph 3) := by
  apply conjecture_holds 3 (Fin 4) (cycleGraph 4) _ (cycleGraph 3)
  · exact fun _ => cycleGraph_degree_three_le
  · norm_num [cycleGraph_degree_three_le]

private def triangles : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ i.val / 3 = j.val / 3
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance trianglesDecidable : DecidableRel triangles.Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ i.val / 3 = j.val / 3))

-- The target consists of two disjoint triangles.
example {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : (∑ i, (G.degree i : ℚ)) / Fintype.card V ≥ 6) : HasMinor G triangles := by
  exact conjecture_holds 6 V G (by norm_num; exact h) triangles (by decide)

-- The empty host uses the convention that its average degree is zero.
example : HasMinor (⊥ : SimpleGraph (Fin 0)) (⊥ : SimpleGraph (Fin 0)) := by
  exact conjecture_holds 0 (Fin 0) ⊥ (by norm_num) ⊥ (fun i => Fin.elim0 i)

end MathlibExtTest.GraphTheory.TwoRegularMinorForcing
