/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TwoClosedSL.SLThirteen
public import Mathlib.GroupTheory.Sylow
import MathlibExt.GroupTheory.IrreducibleUnipotentSL2
import MathlibExt.GroupTheory.UnitriangularSylow

/-!
# A vector stabilizer and its normalizer in the special linear group

The stabilizer of the first basis vector consists of upper transvections. Its normalizer
stabilizes the line through the vector. A subgroup containing the upper transvections and
an element moving the first line acts irreducibly. Applying the generation theorem for
irreducible subgroups with a nontrivial unipotent shows that it is the full group.
-/

open Matrix MulAction Subgroup
open scoped MatrixGroups

namespace MathlibExt.GroupTheory.TwoClosedSL

local notation "F" => ZMod 13
local notation "V" => Fin 2 → F
local notation "S" => SL(2, F)
local notation "tr" => SpecialLinearGroup.transvection

/-- The first coordinate vector over `ZMod 13`. -/
@[expose] public def axis : V := Pi.single 0 1

/-- The stabilizer in `SL(2, ZMod 13)` of the first coordinate vector. -/
@[expose] public def upper : Subgroup S := stabilizer S axis

/-- The normalizer in `SL(2, ZMod 13)` of the upper transvection subgroup. -/
@[expose] public def borel : Subgroup S := normalizer (upper : Set S)

/-- A matrix in `SL(2, ZMod 13)` sends the first coordinate vector to its first column,
by `Matrix.mulVec_single_one`. -/
public theorem smul_axis (g : S) (i : Fin 2) : (g • axis) i = g i 0 :=
  congrFun (Matrix.mulVec_single_one g.val 0) i

/-- Membership in the vector stabilizer means the first column is `(1, 0)`. -/
private theorem mem_upper {g : S} : g ∈ upper ↔ g 0 0 = 1 ∧ g 1 0 = 0 := by
  rw [upper, mem_stabilizer_iff, funext_iff]
  simp only [smul_axis, Fin.forall_fin_two]
  simp [axis]

/-- The upper transvections in `SL(2, ZMod 13)` form a group of order thirteen by
`Matrix.GeneralLinearGroup.upperUnitriangular_sylow` applied to its image in `GL`. -/
public theorem card_upper : Nat.card upper = 13 := by
  have eq : upper.map SpecialLinearGroup.toGL = GeneralLinearGroup.upperUnitriangular 13 2 := by
    ext g
    rw [GeneralLinearGroup.mem_upperUnitriangular]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨ha, hc⟩ := mem_upper.mp hx
      rw [SpecialLinearGroup.coe_GL_coe_matrix]
      have hd : x 1 1 = 1 := by
        simpa [-SpecialLinearGroup.det_coe, det_fin_two, ha, hc] using x.det_coe
      refine ⟨?_, fun i => by fin_cases i <;> assumption⟩
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact hc | contradiction
    · rintro ⟨h, hd⟩
      have he : g.val.det = 1 := by
        rw [det_of_isUpperTriangular h, Fin.prod_univ_two, hd, hd, one_mul]
      exact ⟨.mk g.val he, mem_upper.mpr ⟨hd _, h (by decide : (0 : Fin 2) < 1)⟩, Units.ext rfl⟩
  rw [← card_map_of_injective (f := SpecialLinearGroup.toGL) SpecialLinearGroup.toGL_injective,
    eq, (GeneralLinearGroup.upperUnitriangular_sylow 13 2).2.2.1]
  rfl

/-- A matrix in `SL(2, ZMod 13)` normalizes the upper transvections if and only if its lower
left entry is zero. -/
public theorem mem_borel {g : S} : g ∈ borel ↔ g 1 0 = 0 := by
  rw [borel, mem_normalizer_iff_map_conj_eq, upper, ← MulEquiv.toMonoidHom_eq_coe,
    ← MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  constructor
  · intro h
    have ht : (tr zero_ne_one (1 : F) : S) ∈ stabilizer S (g • axis) := by
      rw [h]
      exact SpecialLinearGroup.transvection_smul_single_fst _ _
    have he := congrFun (mem_stabilizer_iff.mp ht) 0
    rw [smul_axis] at he
    simpa [SpecialLinearGroup.smul_def, SpecialLinearGroup.transvection_coe, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, axis] using he
  · intro h
    have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one
      (show g 0 0 * g 1 1 = 1 by
        simpa [-SpecialLinearGroup.det_coe, det_fin_two, h] using g.det_coe)
    have he : g • axis = g 0 0 • axis := by
      ext i
      rw [smul_axis]
      fin_cases i <;> simp [axis, h]
    rw [he]
    ext t
    rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_comm t]
    exact smul_right_injective V ha |>.eq_iff

/-- Each matrix in `SL(2, ZMod 13)` normalizing the upper transvections acts by a nonzero
scalar on the first axis. -/
public theorem scale_axis {g : S} (hg : g ∈ borel) : ∃ a : Fˣ, g • axis = a • axis := by
  obtain ⟨a, b, ha, rfl⟩ := SpecialLinearGroup.fin_two_exists_eq_mk_of_apply_zero_one_eq_zero
    g (mem_borel.mp hg)
  refine ⟨Units.mk0 a ha, ?_⟩
  ext i
  rw [smul_axis]
  fin_cases i <;> simp [axis, Units.smul_def]

/-- The normalizer of the upper transvections in `SL(2, ZMod 13)` has order `156`. -/
public theorem card_borel : Nat.card borel = 156 := by
  let f : Fˣ × F → borel := fun t =>
    ⟨.mk !![t.1.val, t.2; 0, t.1.val⁻¹] (by
      rw [Matrix.det_fin_two_of, mul_zero, sub_zero, mul_inv_cancel₀ t.1.ne_zero]),
      mem_borel.mpr rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Prod.ext (Units.ext (congrArg (fun g : borel => g.val 0 0) h))
        (congrArg (fun g : borel => g.val 0 1) h)
    · rintro ⟨g, hg⟩
      obtain ⟨a, b, ha, e⟩ := SpecialLinearGroup.fin_two_exists_eq_mk_of_apply_zero_one_eq_zero
        g (mem_borel.mp hg)
      exact ⟨(Units.mk0 a ha, b), Subtype.ext e.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_units, Nat.card_zmod]

/-- Every proper subgroup of `SL(2, ZMod 13)` containing the upper transvections normalizes
them, by `SL2.range_toGL_le_of_irreducible_of_exists_unipotent`. -/
public theorem le_borel_of_upper_le {K : Subgroup S} (hU : upper ≤ K) (hK : K ≠ ⊤) :
    K ≤ borel := by
  intro g hg
  by_contra hn
  have hc : g 1 0 ≠ 0 := mt mem_borel.mpr hn
  let u : S := tr zero_ne_one 1
  have hu : u ∈ K := hU (SpecialLinearGroup.transvection_smul_single_fst _ _)
  apply hK
  apply top_unique
  apply (map_le_map_iff_of_injective (f := SpecialLinearGroup.toGL)
    SpecialLinearGroup.toGL_injective).mp
  rw [Subgroup.map_top]
  apply SL2.range_toGL_le_of_irreducible_of_exists_unipotent
  · intro v hv
    by_cases h : v 1 = 0
    · have h0 : v 0 ≠ 0 := fun e => hv (funext fun i => by fin_cases i <;> simp [h, e])
      refine ⟨_, mem_map_of_mem _ hg, fun c e => ?_⟩
      exact (mul_ne_zero hc h0) (by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h] using congrFun e 1)
    · refine ⟨_, mem_map_of_mem _ hu, fun c e => ?_⟩
      have he : v 1 = c * v 1 := by
        simpa [u, SpecialLinearGroup.transvection_coe, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] using congrFun e 1
      have h1 := mul_right_cancel₀ h ((one_mul _).trans he)
      exact h (by simpa [u, SpecialLinearGroup.transvection_coe, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, ← h1] using congrFun e 0)
  · refine ⟨_, mem_map_of_mem _ hu, ?_, ?_⟩
    · rw [SpecialLinearGroup.coe_GL_coe_matrix, SpecialLinearGroup.transvection_coe,
        add_sub_cancel_left, sq, single_mul_single_of_ne _ _ _ _ one_ne_zero]
    · intro he
      have e : u = 1 := SpecialLinearGroup.toGL_injective (he.trans (map_one _).symm)
      simpa [u, SpecialLinearGroup.transvection_coe] using congrArg (fun A : S => A 0 1) e

/-- If a matrix in `SL(2, ZMod 13)` centralizes the upper transvections, its square fixes the
first coordinate vector. -/
public theorem sq_mem_upper_of_centralizes {g : S} (h : g ∈ centralizer (upper : Set S)) :
    g ^ 2 ∈ upper := by
  have e := mem_centralizer_iff.mp h (tr zero_ne_one (1 : F))
    (SpecialLinearGroup.transvection_smul_single_fst _ _)
  have hc : g 1 0 = 0 := by
    simpa [SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun x : S => x 0 0) e
  have hd : g 0 1 + g 1 1 = g 0 0 + g 0 1 := by
    simpa [SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun x : S => x 0 1) e
  have hd' : g 1 1 = g 0 0 := add_left_cancel (hd.trans (add_comm _ _))
  have ha : g 0 0 * g 0 0 = 1 := by
    simpa [-SpecialLinearGroup.det_coe, det_fin_two, hc, hd'] using g.det_coe
  simp [mem_upper, sq, Matrix.mul_apply, Fin.sum_univ_two, hc, ha]

end MathlibExt.GroupTheory.TwoClosedSL
