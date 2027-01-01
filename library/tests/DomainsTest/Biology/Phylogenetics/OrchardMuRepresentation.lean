/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.OrchardMuRepresentation

open Domains.Biology.Phylogenetics.OrchardMuRepresentation

private def fork : Finset (Fin 3 × Fin 3) := {(2, 0), (2, 1)}

-- The two-leaf tree branches at its root without a stem.
example : IsNetworkOn 2 (fun i : Fin 2 => i.castLE (by decide +kernel)) fork := by
  refine ⟨⟨⟨fun i => 3 - i.val, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩

-- There is one trivial path from a leaf to itself.
example : (modifiedVector id fork 0).2 0 = 1 := by
  simp [modifiedVector, Digraph.pathsBetween_self]

-- A reticulation directly below a reticulation violates stack-freeness.
example : ¬ StackFree ({(5, 3), (4, 3), (3, 2), (4, 2)} : Finset (ℕ × ℕ)) := by
  unfold StackFree
  decide +kernel

-- The representation does not distinguish even these two arc sets on the same vertex type.
example : ∃ (ι : Fin 4 → Fin 14) (G H : Finset (Fin 14 × Fin 14)),
    G ≠ H ∧ representation ι G = representation ι H := by
  obtain ⟨ι, G, H, -, -, -, -, -, -, -, -, h, eq, -⟩ := exists_nonbinary_collision
  refine ⟨ι, G, H, ?_, eq⟩
  rintro rfl
  apply h
  rw [Domains.Biology.Phylogenetics.TreeChildEmbeddedTreesIdentifiability.networkIso_iff]
  exact ⟨Equiv.refl _, fun _ _ => Iff.rfl, fun _ => rfl⟩
