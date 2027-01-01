/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TwoClosedSL.Lines
import Mathlib.Tactic.Ring

/-!
# Vector representatives of orbits

A point fixed by the upper transvections is the image of the first coordinate vector under
an equivariant map from the nonzero vectors. If the point stabilizer preserves the line of
that vector, its multipliers describe precisely the fibers. Pair orbits then determine a
determinant up to these multipliers.
-/

open Matrix MulAction Subgroup
open scoped MatrixGroups

namespace MathlibExt.GroupTheory.TwoClosedSL

local notation "F" => ZMod 13
local notation "V" => Fin 2 → F
local notation "S" => SL(2, F)

/-- The first coordinate vector is nonzero by `Pi.single_ne_zero_iff`. -/
public theorem axis_ne_zero : axis ≠ 0 :=
  Pi.single_ne_zero_iff.mpr one_ne_zero

/-- Every nonzero two-component vector over `ZMod 13` is the first column of a matrix in
`SL(2, ZMod 13)`, by `IsCoprime.exists_SL2_col` and `Semifield.isCoprime_iff`. -/
public theorem exists_frame {v : V} (hv : v ≠ 0) : ∃ g : S, g • axis = v := by
  have h : IsCoprime (v 0) (v 1) := by
    rw [Semifield.isCoprime_iff]
    by_contra! he
    exact hv (funext fun i => by fin_cases i <;> simp [he.1, he.2])
  obtain ⟨g, h₀, h₁⟩ := h.exists_SL2_col 0
  exact ⟨g, funext fun i => by rw [smul_axis]; fin_cases i <;> assumption⟩

/-- The determinant of the two columns `v` and `w` over `ZMod 13`. -/
@[expose] public def area (v w : V) : F := v 0 * w 1 - v 1 * w 0

/-- The action of `SL(2, ZMod 13)` preserves the determinant of two columns. -/
public theorem area_smul (g : S) (v w : V) : area (g • v) (g • w) = area v w := by
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := (det_fin_two _).symm.trans g.det_coe
  calc
    _ = (g 0 0 * g 1 1 - g 0 1 * g 1 0) * area v w := by
      simp [area, SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    _ = _ := by rw [hd, one_mul]

/-- Scaling each column by a unit scales its determinant by the product of the units. -/
public theorem area_units (a b : Fˣ) (v w : V) :
    area (a • v) (b • w) = (a * b : Fˣ).val * area v w := by
  simp only [area, Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mul]
  ring

/-- The scalar multipliers of the first coordinate vector realized by members of `K`. -/
@[expose] public def multipliers (K : Subgroup S) : Subgroup Fˣ where
  carrier := {a | ∃ g ∈ K, g • axis = a • axis}
  one_mem' := ⟨1, K.one_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨g, hg, he⟩ ⟨k, hk, hf⟩
    exact ⟨k * g, K.mul_mem hk hg, by rw [mul_smul, he, smul_comm k, hf, mul_smul]⟩
  inv_mem' := by
    rintro a ⟨g, hg, he⟩
    exact ⟨g⁻¹, K.inv_mem hg, by rw [inv_smul_eq_iff, smul_comm g, he, inv_smul_smul]⟩

variable {K L : Subgroup S} {a : Fˣ} {v w : V}

private theorem mem_of_axis_eq (hu : upper ≤ K) {g k : S} (hk : k ∈ K)
    (he : g • axis = k • axis) : g ∈ K := by
  have h : k⁻¹ * g ∈ upper := by
    rw [upper, mem_stabilizer_iff, mul_smul, he, inv_smul_smul]
  exact (K.mul_mem_cancel_left (K.inv_mem hk)).mp (hu h)

/-- If `K ≤ L` lie between the upper transvections of `SL(2, ZMod 13)` and their normalizer,
raising a multiplier of `L` to the index of `K` in `L` gives a multiplier of `K`, by
`Subgroup.pow_index_mem`. -/
public theorem multiplier_pow_index (hu : upper ≤ K) (hkl : K ≤ L) (hl : L ≤ borel)
    (ha : a ∈ multipliers L) : a ^ K.relIndex L ∈ multipliers K := by
  have hn : (K.subgroupOf L).Normal := by
    apply (normal_subgroupOf_iff_le_normalizer hkl).mpr
    refine le_normalizer_iff.mpr fun g hg k hk => ?_
    obtain ⟨b, hb⟩ := scale_axis (hl hg)
    obtain ⟨c, hc⟩ := scale_axis (hl (hkl hk))
    apply mem_of_axis_eq hu hk
    have hgi : g⁻¹ • axis = b⁻¹ • axis := by
      rw [inv_smul_eq_iff, smul_comm g, hb, inv_smul_smul]
    rw [mul_smul, mul_smul, hgi, smul_comm k, hc, smul_comm g, smul_comm g, hb,
      smul_comm c b, inv_smul_smul]
  obtain ⟨g, hg, he⟩ := ha
  have pow (n : ℕ) : g ^ n • axis = a ^ n • axis := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih, smul_comm g, he, ← mul_smul, pow_succ]
  refine ⟨g ^ K.relIndex L, ?_, pow _⟩
  exact (K.subgroupOf L).pow_index_mem ⟨g, hg⟩

/-- A multiplier of the vector stabilizer is the identity. -/
public theorem eq_one_of_mem_upper_multipliers (ha : a ∈ multipliers upper) : a = 1 := by
  obtain ⟨g, hg, he⟩ := ha
  apply Units.ext
  have h := congrFun (he.symm.trans (mem_stabilizer_iff.mp hg)) 0
  simpa [axis, Units.smul_def] using h

variable {Ω : Type*} [MulAction S Ω] {x : Ω}

/-- The point represented by `v` in the orbit of `x`, using a matrix with first column `v`.
The value at zero is set to `x` and is not used as a vector representative. -/
@[expose] public noncomputable def point (x : Ω) (v : V) : Ω :=
  if h : v ≠ 0 then (exists_frame h).choose • x else x

/-- When the upper transvections fix `x`, the representative depends only on the first column,
not on the matrix chosen to complete it. -/
public theorem point_smul_axis (hu : upper ≤ stabilizer S x) (g : S) :
    point x (g • axis) = g • x := by
  have hv := (smul_ne_zero_iff_ne g).mpr axis_ne_zero
  rw [point, dite_eq_left hv]
  have h : g⁻¹ * (exists_frame hv).choose ∈ upper := by
    rw [upper, mem_stabilizer_iff, mul_smul, (exists_frame hv).choose_spec, inv_smul_smul]
  simpa only [mul_smul, inv_smul_eq_iff] using mem_stabilizer_iff.mp (hu h)

/-- The vector representative map is equivariant on nonzero vectors when the upper
transvections fix the basepoint. -/
public theorem point_smul (hu : upper ≤ stabilizer S x) (g : S) (hv : v ≠ 0) :
    point x (g • v) = g • point x v := by
  obtain ⟨k, rfl⟩ := exists_frame hv
  rw [← mul_smul, point_smul_axis hu, point_smul_axis hu, mul_smul]

/-- For a nonzero vector, scaling by a multiplier of the point stabilizer does not change
the represented point when the upper transvections of `SL(2, ZMod 13)` fix the basepoint. -/
public theorem point_scale (hu : upper ≤ stabilizer S x) (hv : v ≠ 0)
    (ha : a ∈ multipliers (stabilizer S x)) : point x (a • v) = point x v := by
  obtain ⟨k, rfl⟩ := exists_frame hv
  obtain ⟨g, hg, he⟩ := ha
  rw [← smul_comm k a, ← he, ← mul_smul, point_smul_axis hu, point_smul_axis hu, mul_smul,
    mem_stabilizer_iff.mp hg]

/-- If the basepoint stabilizer lies between the upper transvections and their normalizer,
nonzero vectors representing the same point differ by a multiplier of the stabilizer. -/
public theorem scale_of_point_eq (hu : upper ≤ stabilizer S x) (hb : stabilizer S x ≤ borel)
    (hv : v ≠ 0) (hw : w ≠ 0) (he : point x v = point x w) :
    ∃ a ∈ multipliers (stabilizer S x), v = a • w := by
  obtain ⟨g, rfl⟩ := exists_frame hv
  obtain ⟨k, rfl⟩ := exists_frame hw
  rw [point_smul_axis hu, point_smul_axis hu] at he
  have ht : k⁻¹ * g ∈ stabilizer S x := by
    rw [mem_stabilizer_iff, mul_smul, he, inv_smul_smul]
  obtain ⟨a, ha⟩ := scale_axis (hb ht)
  refine ⟨a, ⟨_, ht, ha⟩, ?_⟩
  rw [← smul_comm k a, ← ha, mul_smul, smul_inv_smul]

/-- For a basepoint stabilizer between the upper transvections and their normalizer, if one
matrix realizes a pair of images of nonzero representatives, the original determinant is the
new determinant times a multiplier of the stabilizer. -/
public theorem area_of_pair (hu : upper ≤ stabilizer S x) (hb : stabilizer S x ≤ borel)
    {v' w' : V} (hv : v ≠ 0) (hw : w ≠ 0) (hv' : v' ≠ 0) (hw' : w' ≠ 0)
    {g : S} (he : point x v' = g • point x v) (hf : point x w' = g • point x w) :
    ∃ a ∈ multipliers (stabilizer S x), area v w = a.val * area v' w' := by
  obtain ⟨a, ha, ea⟩ := scale_of_point_eq hu hb ((smul_ne_zero_iff_ne g).mpr hv) hv'
    ((point_smul hu g hv).trans he.symm)
  obtain ⟨b, hb', eb⟩ := scale_of_point_eq hu hb ((smul_ne_zero_iff_ne g).mpr hw) hw'
    ((point_smul hu g hw).trans hf.symm)
  refine ⟨a * b, mul_mem ha hb', ?_⟩
  rw [← area_smul g v w, ea, eb, area_units]

end MathlibExt.GroupTheory.TwoClosedSL
