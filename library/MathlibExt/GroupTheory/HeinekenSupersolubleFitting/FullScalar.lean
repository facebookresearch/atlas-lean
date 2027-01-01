/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SecondScalar
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.LiftBlocks
public import Mathlib.GroupTheory.NoncommCoprod

/-!
# The scalar identity on a full preimage, without an invariant choice of complement
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
open scoped commutatorElement
variable {G : Type*} [Group G]

/-- In a full preimage `D = W ⊔ U` with `W` a copy of `P` and `U` elementary and central in the
derived group, an element central modulo the derived center has difference word on `D` equal to a
fixed power of the eleventh-power map. -/
theorem full_scalar {D W U : Subgroup G} (hW : Nonempty (W ≃* P))
    (hD : D = W ⊔ U) (d : D ≤ R G) (u : U ≤ J G) (eU : Elementary U)
    (x : G) (hx : x ∈ D) (hn : Near D (J G) x) :
    ∃ n : ℕ, ∀ y ∈ D, diffWord x y = (y ^ 11) ^ n := by
  have wD : W ≤ D := hD ▸ le_sup_left
  have hWC : Commuting W U := fun w hw t ht => mem_centralizer_iff.mp (u ht).2 w (d (wD hw))
  obtain ⟨a, ha, b, hb, rfl⟩ := decompose_join hWC (hD ▸ hx)
  have h₂ : (⟨a, ha⟩ : W) ∈ upperCentralSeries W 2 := by
    apply mem_upperCentralSeries_succ_iff.mpr
    intro w; rw [upperCentralSeries_one]; apply mem_center_iff.mpr
    have hh := hn w.val (wD w.property)
    rw [commutatorElement_mul_left_eq_conj_mul,
      commutatorElement_eq_one_iff_commute.mpr (hWC _ w.property b hb).symm] at hh
    simp only [mul_one, mul_inv_cancel, one_mul] at hh
    exact fun v => Subtype.ext (mem_centralizer_iff.mp hh.2 v.val (d (wD v.property)))
  obtain ⟨n, hs⟩ := copy_scalar hW.some _ h₂
  let φ := W.subtype.noncommCoprod U.subtype (fun w t => hWC _ w.property _ t.property)
  refine ⟨n, fun y hy => ?_⟩
  obtain ⟨v, hv, t, ht, rfl⟩ := decompose_join hWC (hD ▸ hy)
  let X : W × U := (⟨a, ha⟩, ⟨b, hb⟩)
  let Y : W × U := (⟨v, hv⟩, ⟨t, ht⟩)
  have hh : diffWord X Y = (Y ^ 11) ^ n := by
    apply Prod.ext (hs Y.1)
    apply Subtype.ext
    change (t * b)⁻¹ * (b * t) = (t ^ 11) ^ n
    rw [(eU.1 b hb t ht).eq, inv_mul_cancel, eU.2 t ht, one_pow]
  change diffWord (φ X) (φ Y) = (φ Y ^ 11) ^ n
  rw [← hom_diffWord, ← map_pow, ← map_pow, hh]

/-- If the difference word with `x` on a normal subgroup is a fixed power of the eleventh-power
map, conjugation fixes `x` modulo the center of that subgroup. -/
theorem fixed_of_scalar {D : Subgroup G} [hD : D.Normal] {x : G} (hx : x ∈ D)
    {n : ℕ} (hs : ∀ y ∈ D, diffWord x y = (y ^ 11) ^ n) (g : G) : ⁅g, x⁆ ∈ innerCenter D := by
  let a := MulAut.conj g
  have hx' : a x ∈ D := hD.conj_mem x hx g
  have he (y : G) (hy : y ∈ D) : diffWord (a x) y = diffWord x y := by
    have hy' : a.symm y ∈ D := by
      change g⁻¹ * y * g ∈ D
      simpa only [inv_inv] using hD.conj_mem y hy g⁻¹
    rw [hs y hy]
    simpa only [diffWord, map_inv, map_mul, map_pow, MulEquiv.apply_symm_apply] using
      congrArg a (hs (a.symm y) hy')
  change a x * x⁻¹ ∈ innerCenter D
  refine ⟨D.mul_mem hx' (D.inv_mem hx), mem_centralizer_iff.mpr ?_⟩
  intro y hy
  have hm := congrArg (fun v => a x * v * y * x⁻¹) (he y⁻¹ (D.inv_mem hy))
  simpa only [diffWord, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
    mul_inv_cancel, mul_one] using hm

end HeinekenWitness.Key
