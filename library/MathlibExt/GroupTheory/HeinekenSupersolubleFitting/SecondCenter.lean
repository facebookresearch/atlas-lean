/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Characters

/-!
# The action on the second center modulo the center
-/

@[expose] public section

namespace HeinekenWitness

open scoped commutatorElement

private theorem commute_coords {x : P} (hx : x ∈ Subgroup.upperCentralSeries P 2) (y : P) :
    (x * y).d = (y * x).d ∧ (x * y).e = (y * x).e := by
  have hc := Subgroup.mem_upperCentralSeries_succ_iff.mp hx y
  rw [Subgroup.upperCentralSeries_one, center_P] at hc
  obtain ⟨u, hu⟩ := hc
  change zP u.toAdd = ⁅x, y⁆ at hu
  have hprod : x * y = zP u.toAdd * (y * x) := by
    rw [hu, commutatorElement_def]
    simp [mul_assoc]
  constructor
  · calc
      _ = (zP u.toAdd * (y * x)).d := congrArg P.d hprod
      _ = _ := by change (product (zP u.toAdd) _).d = _; simp [product, zP]
  · calc
      _ = (zP u.toAdd * (y * x)).e := congrArg P.e hprod
      _ = _ := by change (product (zP u.toAdd) _).e = _; simp [product, zP]

/-- In the second center of `P`, the first two short coordinates and the reduced long coordinate
vanish. -/
theorem second_coords {x : P} (hx : x ∈ Subgroup.upperCentralSeries P 2) :
    x.b = 0 ∧ x.d = 0 ∧ red x.t = 0 := by
  have h := commute_coords hx c
  change (product x c).d = (product c x).d ∧ (product x c).e = (product c x).e at h
  simp only [product, c, add_zero, map_one, one_mul, mul_one, one_pow, zero_add, mul_zero,
    add_eq_left] at h
  obtain ⟨hb, hrest⟩ := h
  have hcancel : ∀ v : F, 2 * v = 0 → v = 0 := by decide
  have hd : x.d = 0 := hcancel _ (by simpa [hb] using hrest)
  have j := (commute_coords hx b).1
  change (product x b).d = (product b x).d at j
  exact ⟨hb, hd, hcancel _ (by simpa [product, b, hd, mul_comm] using j.symm)⟩

private theorem flag_one_eq : flag 1 = N := by
  ext g
  constructor
  · intro hg
    change Same 5 g 1 at hg
    have hq := hg.1 (by decide)
    have hred : red g.left.t = 0 := (hg.2.1 (by decide)).trans red.map_zero
    obtain ⟨u, hu⟩ := central_preimage _ hred
    exact ⟨Multiplicative.ofAdd u, SemidirectProduct.ext
      (P.ext (hg.2.2.1 (by decide)).symm (hg.2.2.2.1 (by decide)).symm
        (hg.2.2.2.2.1 (by decide)).symm hu) hq.symm⟩
  · rintro ⟨u, rfl⟩
    change Same 5 (⟨zP u.toAdd, 1⟩ : H) ⟨⟨0, 0, 0, 0⟩, 1⟩
    simp [Same, zP]

/-- Commutators between the embedded second center of `P` and `H` belong to the line `N`. -/
theorem action_on_second_center : ⁅(Subgroup.upperCentralSeries P 2).map embedP, ⊤⁆ ≤ N := by
  apply Subgroup.commutator_le.mpr
  rintro _ ⟨x, hx, rfl⟩ h _
  obtain ⟨hb, hd, ht⟩ := second_coords hx
  have heq : prefixCon 5 (embedP x * h) (h * embedP x) := by
    change Same 5 ⟨product x (scale 1 h.left), 1 * h.right⟩
      ⟨product h.left (scale h.right x), h.right * 1⟩
    simp [Same, product, scale, hb, hd, ht, add_comm]
  rw [← flag_one_eq]
  change prefixCon 5 ⁅embedP x, h⁆ 1
  rw [show ⁅embedP x, h⁆ = (embedP x * h) * (h * embedP x)⁻¹ by simp [commutatorElement_def,
    mul_assoc]]
  simpa only [mul_inv_cancel] using
    (prefixCon 5).mul heq ((prefixCon 5).refl ((h * embedP x)⁻¹))

end HeinekenWitness
