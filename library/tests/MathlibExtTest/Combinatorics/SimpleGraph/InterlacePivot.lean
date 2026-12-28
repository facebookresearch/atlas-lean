/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.InterlacePivot
import Mathlib.Combinatorics.SimpleGraph.Hasse

open SimpleGraph SimpleGraph.Interlace Finset
open scoped symmDiff

private abbrev P := pathGraph 4
private abbrev B := edgePivot P 1 2
private instance : DecidableRel B.Adj := fun i j => by
  unfold B edgePivot localComplement; infer_instance

-- Arratia–Bollobás–Sorkin, A two-variable interlace polynomial, §3, before Prop. 8 (p. 8):
-- pivoting on the middle edge of the three-edge path. Here the four-cycle has edges 02, 21, 13, 30.
example : B.Adj 0 2 ∧ B.Adj 2 1 ∧ B.Adj 1 3 ∧ B.Adj 3 0 ∧ ¬B.Adj 0 1 ∧ ¬B.Adj 2 3 := by
  decide +kernel

-- The whole two-variable polynomial is NOT pivot invariant. At (1, 2) the
-- path has eight independent sets whereas the four-cycle has seven.
example : evalOn P univ (1 : ℤ) 2 = 8 ∧ evalOn B univ (1 : ℤ) 2 = 7 := by
  rw [← computeOn_eq_evalOn, ← computeOn_eq_evalOn]; decide +kernel

-- The one-variable nullity specialization IS invariant: over either graph
-- the 16 subsets fall into the same classes. At (2, 3) this weights them by 2^nullity.
example : evalOn P univ (2 : ℤ) 3 = evalOn B univ 2 3 := by
  rw [← computeOn_eq_evalOn, ← computeOn_eq_evalOn]; decide +kernel

-- Verify a genuinely bivariate value, including the nonzero correction term.
example : evalOn P univ (3 : ℤ) 4 = computeOn P (univ.erase 1) 3 4 +
    computeOn B (univ.erase 1) 3 4 + 3 * computeOn B ((univ.erase 1).erase 2) 3 4 := by
  rw [← computeOn_eq_evalOn]; decide +kernel

-- Finite support in an infinite ambient graph: no Fintype ℕ is necessary.
example (G : SimpleGraph ℕ) (h : G.Adj 2 9) : principalNullity (edgePivot G 2 9) {4, 9} =
    principalNullity G {2, 4} := by
  have e : ({2, 4} : Finset ℕ) ∆ {2, 9} = {4, 9} := by decide
  rw [← e]; exact principalNullity_edgePivot G h _

-- Zero vertices give the unit, while four isolated vertices give y^4.
example : evalOn P ∅ (-7 : ℤ) 0 = 1 ∧ evalOn (⊥ : SimpleGraph (Fin 4)) univ (-7 : ℤ) 3 = 81 := by
  rw [← computeOn_eq_evalOn, ← computeOn_eq_evalOn]; decide +kernel
