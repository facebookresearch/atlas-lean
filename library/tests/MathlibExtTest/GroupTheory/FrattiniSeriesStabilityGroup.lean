/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FrattiniSeriesStabilityGroup
import Mathlib.Data.ZMod.Basic

/-!
# Inversion on the cyclic group of order four

Inversion moves a generator, but its displacement is always a square and therefore belongs to
the Frattini subgroup. This gives a nonidentity stability group for a one-step series.
-/

open Subgroup

private abbrev C := Multiplicative (ZMod 4)

private theorem square_mem (x : C) : x ^ 2 ∈ frattini C := by
  have hp : IsPGroup 2 C := IsPGroup.of_card (n := 2) (by simp [C, Nat.card_eq_fintype_card])
  change x ^ 2 ∈ ⨅ H : Subgroup C, ⨅ _ : IsCoatom H, H
  simp only [Subgroup.mem_iInf]
  intro H hH
  rw [← hp.isCoatom_iff_index_eq_prime.mp hH]
  exact H.pow_index_mem x

private theorem inversion_ne_one : (MulEquiv.inv C : MulAut C) ≠ 1 := by
  intro h
  have hx := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 4))
  exact (by decide : -(1 : ZMod 4) ≠ 1) (congrArg Multiplicative.toAdd hx)

open MathlibExt.GroupTheory.FrattiniSeriesStabilityGroupKourovka4Problem12Wanted

private def fixer : Subgroup (MulAut C) where
  carrier := {a | ∀ x : C, QuotientGroup.mk' (frattini C) (a x) = QuotientGroup.mk' (frattini C) x}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb x := (ha (b x)).trans (hb x)
  inv_mem' {a} ha x := by simpa using (ha (a.symm x)).symm

example : fixer ≠ ⊥ ∧ Group.IsNilpotent fixer := by
  constructor
  · have hm : MulEquiv.inv C ∈ fixer := fun x => QuotientGroup.eq.mpr (by
        simpa [pow_two] using square_mem x)
    intro h
    exact inversion_ne_one (h ▸ hm : (MulEquiv.inv C : MulAut C) ∈ ⊥)
  · let S : ℕ → Subgroup C := fun i => if i = 0 then ⊤ else frattini C
    apply frattiniSeriesStabilityGroupNilpotent_holds C _ 1 S (by simp [S]) (by simp [S])
    · intro i
      dsimp only [S]
      split <;> infer_instance
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp [S]
    · intro a ha i hi x _
      obtain rfl : i = 0 := by omega
      exact QuotientGroup.eq.mp (ha x).symm
