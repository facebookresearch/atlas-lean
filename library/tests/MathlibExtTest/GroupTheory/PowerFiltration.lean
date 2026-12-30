/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PowerFiltration

/-!
# Power filtrations: a cyclic example
-/

open Subgroup

-- The iterated subgroups of `p`-th powers of a finite commutative `p`-group form a power
-- filtration, and in it every element of the term of index `a + l` is a `p ^ l`-th power.
example {G : Type*} [CommGroup G] [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    {k a l : ℕ} (hk : powSeries p (⊤ : Subgroup G) k = ⊥) {z : G}
    (hz : z ∈ powSeries p (⊤ : Subgroup G) (a + l)) :
    ∃ w ∈ powSeries p (⊤ : Subgroup G) a, w ^ p ^ l = z := by
  have hs : IsStronglyPowerful p (⊤ : Subgroup G) := by
    unfold IsStronglyPowerful
    rw [commutator_le]
    intro a _ b _
    rw [commutatorElement_eq_one_iff_mul_comm.2 (mul_comm a b)]
    exact one_mem _
  exact (hs.isPowerFiltration hG).exists_pow_pow_eq hk l hz

-- The constant sequence with nontrivial value is not a power filtration of a group of order two.
example : ¬ IsPowerFiltration 2 fun _ => (⊤ : Subgroup (Multiplicative (ZMod 2))) := by
  intro h
  have h0 : powSubgroup 2 (⊤ : Subgroup (Multiplicative (ZMod 2))) ≤ ⊥ :=
    powSubgroup_le_iff.2 fun x _ =>
      mem_bot.2 ((by decide : ∀ x : Multiplicative (ZMod 2), x ^ 2 = 1) x)
  have h1 := h0 ((h.succ_eq 0).le (mem_top (Multiplicative.ofAdd (1 : ZMod 2))))
  exact absurd (mem_bot.1 h1) (by decide)
