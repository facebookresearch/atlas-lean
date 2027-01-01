/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.BrownianMotionTree
import Mathlib.Tactic.NormNum

/-! # Shared edges, leaf paths and star concentrations -/

open Domains.Biology.Phylogenetics.BrownianMotionTree
open scoped symmDiff

namespace DomainsTest.Biology.Phylogenetics.BrownianMotionTree

-- On the quartet with the first two observed leaves forming a cherry, all lengths are one.
private def quartet : Finset (Finset (Fin 3)) := insert {0, 1} (star 3)

example : covariance quartet (fun _ => (1 : ℕ)) 0 0 = 3 := by decide
example : covariance quartet (fun _ => (1 : ℕ)) 0 1 = 2 := by decide
example : covariance quartet (fun _ => (1 : ℕ)) 0 2 = 1 := by decide

example : (leafPath quartet (some 0) ∆ leafPath quartet (some 2)).card = 3 := by decide
example : (leafPath quartet none ∆ leafPath quartet (some 2)).card = 2 := by decide

-- Rerooting at the first observed leaf puts the other side of the split below the root.
example : SameTopology quartet (insert {0, 2} (star 3)) := by
  refine ⟨Equiv.swap none (some 0), ?_⟩
  decide

example (S : Mat 3) (i : Fin 3) : contrast S none (some i) = S i i := rfl

-- The root edge contributes to the diagonal but not the off-diagonal entries.
example (θ : Option (Fin 2) → ℂ) :
    starConcentration θ 0 1 = -(θ (some 0) * θ (some 1)) := by
  simp [starConcentration, concentrationOf]

example (θ : Option (Fin 2) → ℂ) :
    starConcentration θ 0 0 = θ (some 0) * (θ none + θ (some 1)) := by
  simp [starConcentration, concentrationOf, Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Fintype.sum_option, Fin.sum_univ_two, mul_add]
  ring

-- Nonzero edge parameters can still give a singular concentration.
example : (starConcentration (n := 2) (fun i => if i = none then -2 else 1)).det = 0 := by
  rw [det_starConcentration (by decide)]
  norm_num [Fintype.sum_option, Fin.sum_univ_two]

end DomainsTest.Biology.Phylogenetics.BrownianMotionTree
