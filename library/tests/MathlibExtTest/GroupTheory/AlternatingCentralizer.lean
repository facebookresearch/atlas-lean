/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AlternatingCentralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

open Subgroup WantedExt.GroupTheory.AlternatingCentralizerWanted

-- In the ambient group, membership in the image tests both commutation and parity.
example (n : ℕ) (hn : 2 ≤ n) (g : alternatingGroup (Fin n)) (σ : Equiv.Perm (Fin n)) :
    σ ∈ (centralizer {g}).map (alternatingGroup (Fin n)).subtype ↔
      Commute σ (g : Equiv.Perm (Fin n)) ∧ σ.sign = 1 := by
  rw [(alternatingCentralizer_eq_intersection_and_card n hn g).1]
  exact and_congr mem_centralizer_singleton_iff Equiv.Perm.mem_alternatingGroup

-- A three-cycle has no odd permutation in its centralizer in S₃.
example :
    let g : alternatingGroup (Fin 3) :=
      ⟨finRotate 3, Equiv.Perm.finRotate_bit1_mem_alternatingGroup (n := 1)⟩
    (centralizer {g}).map (alternatingGroup (Fin 3)).subtype = centralizer {finRotate 3} := by
  intro g
  apply (alternatingCentralizer_eq_intersection_and_card 3 (by decide) g).2.1
  change centralizer {finRotate 3} ≤ alternatingGroup (Fin 3)
  rw [Equiv.Perm.centralizer_le_alternating_iff, cycleType_finRotate_of_le (by decide)]
  simp [← Multiset.nodup_iff_count_le_one, show Odd (3 : ℕ) from ⟨1, rfl⟩]

-- At the lower bound n = 2, a transposition witnesses the odd branch for the identity.
example : 2 * ENat.card (centralizer {(1 : alternatingGroup (Fin 2))}) =
    ENat.card (centralizer {(1 : Equiv.Perm (Fin 2))}) := by
  apply (alternatingCentralizer_eq_intersection_and_card 2 (by decide) 1).2.2
  refine ⟨Equiv.swap 0 1, ?_, Equiv.Perm.sign_swap (by decide)⟩
  simp [mem_centralizer_singleton_iff]
