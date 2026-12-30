/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.TilingInitialCondition

/-! # Boundary cases for tilings with an initial condition -/

open Cslib.QuadrantTilingWanted

-- On the two-by-two square, columns are constant and the tile increases to the right.
-- The prescribed tile is 1, but the origin carries 0.
example : (fun p : Set.Iic (1 : ℕ) × Set.Iic (1 : ℕ) =>
    (⟨p.1.val, Nat.lt_succ_of_le p.1.property⟩ : Fin 2)) ∈
    (tilingsWithInitialCondition {p | p.1 < p.2} {p | p.1 = p.2} (IsLowerSet.Iic 1)
      Set.self_mem_Iic (fun _ => 1)).1 := by
  refine ⟨fun i => ?_, fun i j _ => ⟨Nat.lt_succ_self i.val, rfl⟩⟩
  rw [Fin.eq_zero i]
  rfl

-- Without pins, even empty compatibility relations suffice on a singleton square.
example : (tilingsWithInitialCondition ∅ ∅ (IsLowerSet.Iic 0)
    Set.self_mem_Iic (Fin.elim0 : Fin 0 → Fin 1)).1.Nonempty := by
  refine ⟨fun _ => 0, fun i => i.elim0, fun i _ hi => ?_⟩
  exact (Nat.not_succ_le_zero i.val hi).elim

-- An empty tile set admits no tiling, even for the empty initial condition.
example : ¬ (tilingsWithInitialCondition Set.univ Set.univ isLowerSet_univ
    (Set.mem_univ 0) (Fin.elim0 : Fin 0 → Fin 0)).1.Nonempty := by
  rintro ⟨tile, _⟩
  exact Fin.elim0 (tile (⟨0, trivial⟩, ⟨0, trivial⟩))
