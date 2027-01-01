/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.LiReidysKappaIntegrality
import Mathlib.Tactic.NormNum

/-! # Tests for integrality of the Li–Reidys coefficients -/

open MetaMathlibExt.HarerZagier WantedExt.Combinatorics.Enumerative.TopologicalChordDiagramsWanted

-- Initial row, both endpoints of the next row, and an interior coefficient in which
-- both predecessors are nonzero (Li–Reidys 2014, Table 2, with n = 2g+t−1).
example : kappa 1 2 = 1 ∧ kappa 2 4 = 21 ∧ kappa 2 5 = 105 ∧ kappa 3 7 = 18018 := by
  norm_num [kappa]

-- Genus zero, and the two positions immediately outside the third row.
example : kappa 0 0 = 0 ∧ kappa 3 5 = 0 ∧ kappa 3 9 = 0 := by
  norm_num [kappa]

-- In the supported range the returned integer witness is strictly positive.
example (g n : ℕ) (hg : 1 ≤ g) (lo : 2 * g ≤ n) (hi : n < 3 * g) :
    ∃ k : ℕ, 0 < k ∧ kappa g n = k := by
  clear hg
  obtain ⟨k, he⟩ := exists_nat_kappa_eq g n
  have pos := kappa_pos lo hi
  rw [he] at pos
  exact ⟨k, by exact_mod_cast pos, he⟩
