/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.DiagonalSwitchGroup
import Mathlib.Data.Fintype.Perm

-- Distinct transpositions have a nonidentity commutator even at the first level.
example : ∃ (G : Type) (_ : Group G) (S : Finset G), IsAmenable G ∧ S.card ≤ 17 ∧
    ∃ g : G, g ≠ 1 ∧ ∀ x, (SimpleGraph.mulCayley (S : Set G)).dist x (x * g) ≤ 128 := by
  let p (i : Bool) (_ : ℕ) := Equiv.swap (0 : Fin 3) (if i then 1 else 2)
  obtain ⟨G, inst, S, _, ha, hc, h⟩ := DiagonalSwitch.exists_group
    (D := fun _ => Equiv.Perm (Fin 3)) p (by decide) (by intros; simp [p, sq])
  obtain ⟨H, e, he, h⟩ := h 1 (by decide)
  obtain ⟨g, hg, hd⟩ := h true false (by decide)
  refine ⟨G, inst, S, ha, hc, e g, ?_, hd⟩
  intro heq
  have h1 : g = 1 := he (heq.trans (map_one e).symm)
  rw [h1] at hg
  have h0 := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) hg
  change (0 : Fin 3) = 1 at h0
  exact (by decide : (0 : Fin 3) ≠ 1) h0
