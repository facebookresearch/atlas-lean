/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.SubspacePackingDistance

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode Finset

-- In a binary plane only two nonzero vectors have weight one. Any three pairwise
-- disjoint subspaces therefore include a code of distance at least two.
example (C : Fin 3 → LinearCode (ZMod 2) (Fin 2))
    (h : Pairwise fun i j ↦ Disjoint (C i) (C j)) : ∃ i, 2 ≤ (C i).minDist :=
  exists_le_minDist_of_subspace_packing C h 1 (by decide)

-- Equality does not suffice: the two coordinate axes are disjoint subspaces, yet each
-- contains a unit vector and thus has minimum distance one.
private def axis (i : Fin 2) : LinearCode (ZMod 2) (Fin 2) :=
  (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 ↦ ZMod 2) (1 - i)).ker

example : (Pairwise fun i j ↦ Disjoint (axis i) (axis j)) ∧ ∀ i, (axis i).minDist = 1 := by
  constructor
  · intro i j hij
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | ext k; fin_cases k <;>
      first | exact hx | exact hy
  · intro i
    apply le_antisymm _ (one_le_minDist _)
    rw [minDist_eq_minWeight]
    let x : Fin 2 → ZMod 2 := Pi.single i 1
    have hmem : x ∈ axis i := by
      change x (1 - i) = 0
      fin_cases i <;> decide
    have hn : x ≠ 0 := by simp [x]
    apply (minWeight_le hmem hn).trans
    have h : hammingNorm x = 1 := by fin_cases i <;> decide
    rw [h]; rfl
