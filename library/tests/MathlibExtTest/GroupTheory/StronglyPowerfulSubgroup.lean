/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.StronglyPowerfulSubgroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Power subgroups and strongly powerful subgroups: examples
-/

open Subgroup

-- Every subgroup of a commutative group is strongly powerful.
example {G : Type*} [CommGroup G] (p : ℕ) (N : Subgroup G) : IsStronglyPowerful p N := by
  unfold IsStronglyPowerful
  rw [commutator_le]
  intro a _ b _
  rw [commutatorElement_eq_one_iff_mul_comm.2 (mul_comm a b)]
  exact one_mem _

-- The dihedral group of order eight has exponent four and is not commutative, so it is not strongly
-- powerful for `p = 2`.
example : ¬ IsStronglyPowerful 2 (⊤ : Subgroup (DihedralGroup 4)) := by
  intro h
  have hpow : powSubgroup (2 ^ 2) (⊤ : Subgroup (DihedralGroup 4)) ≤ ⊥ :=
    powSubgroup_le_iff.2 fun x _ => by
      rw [mem_bot]
      exact (by decide : ∀ x : DihedralGroup 4, x ^ 2 ^ 2 = 1) x
  have hmem := hpow (h (commutator_mem_commutator (mem_top (DihedralGroup.r 1))
    (mem_top (DihedralGroup.sr 0))))
  rw [mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
  exact absurd hmem (by decide)

-- In a cyclic group of order eight the third iterated subgroup of squares is trivial.
example : powSeries 2 (⊤ : Subgroup (Multiplicative (ZMod 8))) 3 = ⊥ := by
  have h1 : powSeries 2 (⊤ : Subgroup (Multiplicative (ZMod 8))) 1 ≤ (powMonoidHom 4).ker :=
    powSubgroup_le_iff.2 fun x _ =>
      MonoidHom.mem_ker.2 ((by decide : ∀ x : Multiplicative (ZMod 8), (x ^ 2) ^ 4 = 1) x)
  have h2 : powSeries 2 (⊤ : Subgroup (Multiplicative (ZMod 8))) 2 ≤ (powMonoidHom 2).ker :=
    powSubgroup_le_iff.2 fun x hx => by
      have hx4 : x ^ 4 = 1 := MonoidHom.mem_ker.1 (h1 hx)
      exact MonoidHom.mem_ker.2 (by rw [powMonoidHom_apply, ← pow_mul]; exact hx4)
  rw [eq_bot_iff]
  exact powSubgroup_le_iff.2 fun x hx => mem_bot.2 (MonoidHom.mem_ker.1 (h2 hx))

-- One step of the interchange of powers and commutators.
example {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    {M N : Subgroup G} [M.Normal] [N.Normal] (hM : IsStronglyPowerful p M)
    (hN : IsStronglyPowerful p N) : ⁅powSubgroup p M, N⁆ = powSubgroup p ⁅M, N⁆ :=
  powSeries_commutator hG hM hN 1 0
