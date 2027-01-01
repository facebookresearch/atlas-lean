/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TwoClosedSL.LastBlocks
import MathlibExt.GroupTheory.TwoClosedSL.PrimeLabels

/-!
# Rigidity on arbitrary faithful actions

After normalization on the first orbit, the only possible remaining changes are scalar shifts
of order dividing three modulo a stabilizer's multipliers. A pair of vectors on distinct lines
forces the product of their shifts into that subgroup. Using three lines forces the square of
each shift into it as well. This handles the other orbits without assuming they are faithful.
-/

open Matrix MulAction Subgroup
open scoped MatrixGroups

namespace MathlibExt.GroupTheory.TwoClosedSL

local notation "F" => ZMod 13
local notation "V" => Fin 2 → F
local notation "S" => SL(2, F)

variable {Ω : Type*} [MulAction S Ω] {x y : Ω} {σ : Ω → Ω}

/-- In a commutative group, if all three pairwise products lie in a subgroup and the cube
of the first element also lies in it, then the first element lies in the subgroup. -/
public theorem mem_of_cube_and_products {G : Type*} [CommGroup G] {K : Subgroup G} {a b c : G}
    (ha : a ^ 3 ∈ K) (hab : a * b ∈ K) (hac : a * c ∈ K) (hbc : b * c ∈ K) : a ∈ K := by
  have haa : a * a ∈ K := (K.mul_mem_cancel_right hbc).mp (by
    rw [mul_mul_mul_comm]
    exact K.mul_mem hab hac)
  rw [pow_succ, pow_two] at ha
  exact (K.mul_mem_cancel_left haa).mp ha

private theorem shift_product (hu : upper ≤ stabilizer S y) (hb : stabilizer S y ≤ borel)
    (hp : ∀ a b, ∃ g : S, σ a = g • a ∧ σ b = g • b)
    {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) (hd : area v w ≠ 0)
    {a b : Fˣ} (ha : σ (point y v) = point y (a • v)) (he : σ (point y w) = point y (b • w)) :
    a * b ∈ multipliers (stabilizer S y) := by
  obtain ⟨g, h, e⟩ := hp (point y v) (point y w)
  obtain ⟨d, hmem, eq⟩ := area_of_pair hu hb hv hw ((smul_ne_zero_iff_ne a).mpr hv)
    ((smul_ne_zero_iff_ne b).mpr hw) (ha.symm.trans h) (he.symm.trans e)
  rw [area_units, ← mul_assoc] at eq
  have hprod : d * (a * b) = 1 := Units.ext (mul_right_cancel₀ hd (eq.symm.trans (one_mul _).symm))
  exact ((multipliers _).mul_mem_cancel_left hmem).mp (by rw [hprod]; exact one_mem _)

private theorem shifts_trivial (hu : upper ≤ stabilizer S y) (hb : stabilizer S y ≤ borel)
    (hp : ∀ a b, ∃ g : S, σ a = g • a ∧ σ b = g • b)
    (hs : ∀ v : V, v ≠ 0 → ∃ a : Fˣ, a ^ 3 ∈ multipliers (stabilizer S y) ∧
      σ (point y v) = point y (a • v)) : ∀ z ∈ orbit S y, σ z = z := by
  intro z hz
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hz
  have hv := (smul_ne_zero_iff_ne g).mpr axis_ne_zero
  have hw := (smul_ne_zero_iff_ne g).mpr (slope_ne_zero 0)
  have ht := (smul_ne_zero_iff_ne g).mpr (slope_ne_zero 1)
  obtain ⟨a, ha, ea⟩ := hs _ hv
  obtain ⟨b, _, eb⟩ := hs _ hw
  obtain ⟨c, _, ec⟩ := hs _ ht
  have hab := shift_product hu hb hp hv hw (by rw [area_smul]; simp [area, axis, slope]) ea eb
  have hac := shift_product hu hb hp hv ht (by rw [area_smul]; simp [area, axis, slope]) ea ec
  have hbc := shift_product hu hb hp hw ht (by rw [area_smul]; simp [area, slope]) eb ec
  rw [← point_smul_axis hu g, ea, point_scale hu hv (mem_of_cube_and_products ha hab hac hbc)]

private theorem index_three_fixed (hp : ∀ a b, ∃ g : S, σ a = g • a ∧ σ b = g • b)
    (hx : ∀ z ∈ orbit S x, σ z = z) (hi : (stabilizer S y).relIndex (coupling S x y) = 3)
    (hd : 13 ∣ Nat.card (stabilizer S y)) (ht : coupling S x y ≠ ⊤) : σ y = y := by
  obtain ⟨t, hu⟩ := exists_upper_le_conjugate hd
  rw [← stabilizer_smul_eq_stabilizer_map_conj] at hu
  let f := (MulAut.conj t).toMonoidHom
  let L := (coupling S x y).map f
  have hkl : stabilizer S (t • y) ≤ L := by
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact map_mono (stabilizer_le_coupling S x y)
  have hn : L ≠ ⊤ := fun e => ht (map_injective (f := f) (MulAut.conj t).injective
    (e.trans (map_top_of_surjective _ (MulAut.conj t).surjective).symm))
  have hb := le_borel_of_upper_le (hu.trans hkl) hn
  have he : (stabilizer S (t • y)).relIndex L = 3 := by
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact (relIndex_map_map_of_injective _ _ (f := f) (MulAut.conj t).injective).trans hi
  refine shifts_trivial hu (hkl.trans hb) hp ?_ y (by rw [orbit_smul]; exact mem_orbit_self _)
  intro v hv
  obtain ⟨g, rfl⟩ := exists_frame hv
  obtain ⟨l, hl, hs⟩ := exists_coupling_shift hp hx y (g * t)
  have hl' : f l ∈ L := mem_map_of_mem f hl
  obtain ⟨a, ha⟩ := scale_axis (hb hl')
  refine ⟨a, ?_, ?_⟩
  · rw [← he]
    exact multiplier_pow_index hu hkl hb (a := a) ⟨_, hl', ha⟩
  · rw [point_smul_axis hu, ← smul_comm g a, ← ha, ← mul_smul g (f l), point_smul_axis hu]
    change σ (g • t • y) = (g * (t * l * t⁻¹)) • t • y
    simpa only [mul_smul, inv_smul_smul] using hs

private theorem first_orbit_agreement (hp : ∀ a b, ∃ g : S, σ a = g • a ∧ σ b = g • b)
    (hc : Nat.card (stabilizer S x) = 1 ∨ Nat.card (stabilizer S x) = 3 ∨
      Nat.card (stabilizer S x) = 7 ∨ (upper ≤ stabilizer S x ∧
        (Nat.card (stabilizer S x) = 13 ∨ Nat.card (stabilizer S x) = 39))) :
    ∃ g : S, ∀ z ∈ orbit S x, σ z = g • z := by
  rcases hc with h1 | hc
  · obtain ⟨g, hg, -⟩ := hp x x
    refine ⟨g, fun z _ => ?_⟩
    obtain ⟨k, h, e⟩ := hp x z
    have he : g⁻¹ * k ∈ stabilizer S x := by
      rw [mem_stabilizer_iff, mul_smul, ← h, hg, inv_smul_smul]
    rw [card_eq_one.mp h1, mem_bot, inv_mul_eq_one] at he
    rwa [he]
  obtain ⟨g, hg, -⟩ := hp x x
  let τ := fun a => g⁻¹ • σ a
  have ht (a b : Ω) : ∃ k : S, τ a = k • a ∧ τ b = k • b := by
    obtain ⟨k, h, e⟩ := hp a b
    exact ⟨g⁻¹ * k, by simp [τ, h, mul_smul], by simp [τ, e, mul_smul]⟩
  have prime {p : ℕ} (h : Nat.card (stabilizer S x) = p) (hs : p = 3 ∨ p = 7) :
      ∃ k : S, ∀ z ∈ orbit S x, σ z = k • z := by
    have hprime : p.Prime := by rcases hs with rfl | rfl <;> decide
    obtain ⟨k, _, hk⟩ := exists_common_label (α := x) (by simp [τ, hg]) ht hprime h
      (many_stabilizers h hs)
    exact ⟨g * k, fun z hz => by rw [mul_smul, ← hk z hz]; exact (smul_inv_smul g _).symm⟩
  rcases hc with h | h | ⟨hu, h⟩
  · exact prime h (.inl rfl)
  · exact prime h (.inr rfl)
  · exact vector_orbit_agreement hu h hp

/-- In any faithful action of `SL(2, ZMod 13)`, if each ordered pair admits a group element
realizing the given map on it, then one group element realizes the map on the entire set. -/
public theorem faithful_action_agreement (hf : FaithfulSMul S Ω)
    (hp : ∀ a b, ∃ g : S, σ a = g • a ∧ σ b = g • b) : ∃ g : S, ∀ y, σ y = g • y := by
  obtain ⟨x, hx⟩ := exists_first_point hf
  obtain ⟨g, hg⟩ := first_orbit_agreement hp hx
  let τ := fun y => g⁻¹ • σ y
  have ht (a b : Ω) : ∃ k : S, τ a = k • a ∧ τ b = k • b := by
    obtain ⟨k, h, e⟩ := hp a b
    exact ⟨g⁻¹ * k, by simp [τ, h, mul_smul], by simp [τ, e, mul_smul]⟩
  have hfix (z : Ω) (hz : z ∈ orbit S x) : τ z = z := by simp [τ, hg z hz]
  refine ⟨g, fun y => inv_smul_eq_iff.mp (show τ y = y from ?_)⟩
  rcases coupling_cases (x := x) (hx.imp_right fun h => h.imp_right fun e =>
      e.imp_right And.right) y with h | ⟨hi, hd, hn⟩
  · obtain ⟨l, hl, he⟩ := exists_coupling_shift ht hfix y 1
    simpa only [one_smul, mem_stabilizer_iff.mp (relIndex_eq_one.mp h hl)] using he
  · exact index_three_fixed ht hfix hi hd hn

end MathlibExt.GroupTheory.TwoClosedSL
