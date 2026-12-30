/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Flag
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Central
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.QuotientBound

/-!
# The concrete class-four lower central series bound
-/

@[expose] public section

namespace HeinekenWitness

open scoped commutatorElement

private def L (i : ℕ) : Subgroup P := (flag i).comap embedP

private theorem bracket_mem (i : ℕ) (x y : P)
    (h : Same (6 - i) (embedP (x * y)) (embedP (y * x))) : ⁅x, y⁆ ∈ L i := by
  let r := prefixCon (6 - i)
  have hr : r (embedP (x * y)) (embedP (y * x)) := h
  have hmul := r.mul hr (r.refl ((embedP (y * x))⁻¹))
  change r (embedP ⁅x, y⁆) 1
  rw [show ⁅x, y⁆ = (x * y) * (y * x)⁻¹ by simp [commutatorElement_def, mul_assoc],
    map_mul, map_inv]
  simpa only [mul_inv_cancel] using hmul

private theorem first_step : ⁅(⊤ : Subgroup P), ⊤⁆ ≤ L 3 := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  apply bracket_mem
  change Same 3 (⟨product x y, 1⟩ : H) ⟨product y x, 1⟩
  simp [Same, product, add_comm]

private theorem second_step : ⁅L 3, ⊤⁆ ≤ L 2 := by
  apply Subgroup.commutator_le.mpr
  intro x hx y _
  change Same 3 (⟨x, 1⟩ : H) 1 at hx
  have hr : red x.t = 0 := (hx.2.1 (by decide)).trans red.map_zero
  have hb : x.b = 0 := hx.2.2.1 (by decide)
  apply bracket_mem
  change Same 4 (⟨product x y, 1⟩ : H) ⟨product y x, 1⟩
  simp [Same, product, hr, hb, add_comm]

private theorem third_step : ⁅L 2, ⊤⁆ ≤ L 1 := by
  apply Subgroup.commutator_le.mpr
  intro x hx y _
  change Same 4 (⟨x, 1⟩ : H) 1 at hx
  have hr : red x.t = 0 := (hx.2.1 (by decide)).trans red.map_zero
  have hb : x.b = 0 := hx.2.2.1 (by decide)
  have hd : x.d = 0 := hx.2.2.2.1 (by decide)
  apply bracket_mem
  change Same 5 (⟨product x y, 1⟩ : H) ⟨product y x, 1⟩
  simp [Same, product, hr, hb, hd, add_comm]

private theorem last_step : L 1 ≤ Subgroup.center P := by
  intro x hx
  change Same 5 (⟨x, 1⟩ : H) 1 at hx
  have hr : red x.t = 0 := (hx.2.1 (by decide)).trans red.map_zero
  obtain ⟨u, hu⟩ := central_preimage _ hr
  rw [center_P]
  exact ⟨Multiplicative.ofAdd u, P.ext (hx.2.2.1 (by decide)).symm (hx.2.2.2.1 (by decide)).symm
    (hx.2.2.2.2.1 (by decide)).symm hu⟩

/-- If the first and reduced long coordinates of `x` and `y` have zero determinant, every fourfold
commutator beginning with `x` and `y` vanishes. -/
theorem fourfold_of_cross_eq (x y z w : P) (h : red y.t * x.b = red x.t * y.b) :
    ⁅⁅⁅x, y⁆, z⁆, w⁆ = 1 := by
  have hxy : ⁅x, y⁆ ∈ L 2 := by
    apply bracket_mem
    change Same 4 (⟨product x y, 1⟩ : H) ⟨product y x, 1⟩
    simp [Same, product, h, add_comm, add_left_comm, add_assoc]
  have hxyz := last_step (third_step (Subgroup.commutator_mem_commutator hxy (Subgroup.mem_top z)))
  have hw := Subgroup.mem_center_iff.mp hxyz w
  change w * ⁅⁅x, y⁆, z⁆ = ⁅⁅x, y⁆, z⁆ * w at hw
  rw [commutatorElement_def, ← hw, mul_inv_cancel_right, mul_inv_cancel]

/-- The lower central series of the whole coordinate group, indexed from zero. -/
abbrev lc := (⊤ : Subgroup P).lowerCentralSeries

/-- The term with index four of the lower central series is trivial. -/
theorem fourth_term_bot : lc 4 = ⊥ := by
  have h₁ : lc 1 ≤ L 3 := first_step
  have h₂ : lc 2 ≤ L 2 := (Subgroup.commutator_mono h₁ le_rfl).trans second_step
  have h₃ : lc 3 ≤ L 1 := (Subgroup.commutator_mono h₂ le_rfl).trans third_step
  exact Subgroup.lowerCentralSeries_succ_eq_bot ⊤ (h₃.trans last_step)

/-- The lower central series of `P` terminates. -/
instance instNilpotentP : Group.IsNilpotent P := Subgroup.nilpotent_iff_lowerCentralSeries.mpr
  ⟨4, fourth_term_bot⟩

/-- The coordinate group has nilpotency class exactly four. -/
theorem class_P : Group.nilpotencyClass P = 4 := by
  have hu := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp fourth_term_bot
  have he : ⁅⁅⁅b, c⁆, c⁆, c⁆ ∈ lc 3 := Subgroup.commutator_mem_commutator
    (Subgroup.commutator_mem_commutator (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top b) (Subgroup.mem_top c)) (Subgroup.mem_top c)) (Subgroup.mem_top c)
  have hn : ¬Group.nilpotencyClass P ≤ 3 := by
    intro h
    have hbot : lc 3 = ⊥ := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr h
    rw [hbot, Subgroup.mem_bot] at he
    exact (by decide : ⁅⁅⁅b, c⁆, c⁆, c⁆ ≠ 1) he
  omega

/-- Quotienting `P` by its center leaves a group of nilpotency class three. -/
theorem class_central_quotient : Group.nilpotencyClass (P ⧸ Subgroup.center P) = 3 := by
  rw [Group.nilpotencyClass_quotient_center, class_P]

end HeinekenWitness
