/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GolodGroupTrivialCentre
import Mathlib.RingTheory.Nilpotent.Lemmas

open MathlibExt.GroupTheory.GolodGroupTrivialCentreKourovka11Problem101Wanted

variable (k N : Type) [Field k] [NonUnitalRing N] [Module k N] [IsScalarTower k N N]
  [SMulCommClass k N N]

-- Nilpotence ensures that no generator is lost by defining the group inside the units.
example {r : ℕ} (y : Fin r → N) (i : Fin r) (h : IsNilpotent (y i : Unitization k N)) :
    ∃ u : golodGroup k N y, u.val.val = 1 + (y i : Unitization k N) := by
  obtain ⟨u, hu⟩ := h.isUnit_one_add
  exact ⟨⟨u, Subgroup.subset_closure ⟨i, hu⟩⟩, hu⟩

-- The empty generating family alone gives a trivial group, but cannot witness the theorem.
example (y : Fin 0 → N) : golodGroup k N y = ⊥ := by
  rw [golodGroup, eq_bot_iff, Subgroup.closure_le]
  rintro _ ⟨i, _⟩
  exact Fin.elim0 i

-- Use the witness at length one: its non-unital algebra cannot be the zero algebra.
example : ∃ (k : Type) (_ : Field k) (N : Type) (_ : NonUnitalRing N) (_ : Module k N)
    (_ : IsScalarTower k N N) (_ : SMulCommClass k N N) (r : ℕ) (y : Fin r → N),
    Nontrivial N ∧ Subgroup.center (golodGroup k N y) = ⊥ := by
  obtain ⟨k, fk, _, _, _, N, rn, mn, st, sc, r, y, _, _, _, hp, hc⟩ :=
    golodGroupWithTrivialCentre_holds
  obtain ⟨v, hv⟩ := hp 1
  refine ⟨k, fk, N, rn, mn, st, sc, r, y, ⟨v 0, 0, ?_⟩, hc⟩
  intro h
  exact hv (by simp [List.ofFn_succ, h])
