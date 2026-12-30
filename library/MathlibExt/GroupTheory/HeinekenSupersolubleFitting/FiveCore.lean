/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Derived
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The witness has trivial five-core
-/

@[expose] public section

namespace HeinekenWitness.WitnessCore

private instance instNormalN : N.Normal := N_normal

/-- An element of `H` centralizing the generator of the line has trivial five-component. -/
theorem centralizing_line {g : H}
    (h : g * line (Multiplicative.ofAdd 1) = line (Multiplicative.ofAdd 1) * g) : g.right = 1 := by
  have he := congrArg SemidirectProduct.left h
  change g.left * scale g.right (zP 1) = zP 1 * scale 1 g.left at he
  rw [scale_one, ← zP_comm] at he
  have hu := congrArg P.t (mul_left_cancel he)
  change weight g.right * central 1 = central 1 at hu
  rw [weight_central, mul_one] at hu
  have hs := central_inj hu
  exact (by decide : ∀ v : ZMod 5, s (Multiplicative.ofAdd v) = 1 → v = 0) g.right.toAdd hs

/-- The semidirect product `H` has trivial five-core. -/
theorem noNormalFive_H (K : Subgroup H) [K.Normal] (hK : IsPGroup 5 K) : K = ⊥ := by
  have hpN : IsPGroup 11 N := IsPGroup.of_card (n := 1) (by rw [card_N, pow_one])
  have hdis := IsPGroup.disjoint_of_coprime hK hpN (by decide)
  have hzc := Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    (Subgroup.commutator_eq_bot_of_disjoint hdis)
  have hder : K ≤ commutator H := by
    intro k hk
    rw [derived_H, SemidirectProduct.range_inl_eq_ker_rightHom]
    exact centralizing_line (Subgroup.mem_centralizer_iff.mp (hzc hk) _ ⟨_, rfl⟩).symm
  have hpP : IsPGroup 11 P := IsPGroup.of_card card_P
  have hpR : IsPGroup 11 (commutator H) := by
    rw [derived_H]; exact hpP.of_surjective embedP.rangeRestrict embedP.rangeRestrict_surjective
  exact (IsPGroup.disjoint_of_coprime hK hpR (by decide)).eq_bot_of_le hder

end HeinekenWitness.WitnessCore
