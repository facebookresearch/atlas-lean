/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DirichletCharacter.JacobiCharacter
import MathlibExt.NumberTheory.DirichletCharacter.PartialSumFourier
import Mathlib.Tactic.NormNum.LegendreSymbol

open DirichletCharacter Finset

private noncomputable abbrev χ₃ : DirichletCharacter ℂ 3 := jacobiCharacter 3

private theorem chi3_two : χ₃ 2 = -1 := by
  change jacobiCharacter 3 ((2 : ℕ) : ZMod 3) = -1
  rw [jacobiCharacter_natCast]
  norm_num

private theorem chi3_ne_one : χ₃ ≠ 1 := by
  intro h
  have hunit : IsUnit (2 : ZMod 3) := (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)
  have hv := DFunLike.congr_fun h 2
  rw [chi3_two, MulChar.one_apply hunit] at hv
  norm_num at hv

private theorem chi3_primitive : χ₃.IsPrimitive := by
  rw [isPrimitive_def]
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp χ₃.conductor_dvd_level).resolve_left
    (fun h => chi3_ne_one ((eq_one_iff_conductor_eq_one (χ := χ₃)).mpr h))

@[simp] private theorem chi3_partial_one : χ₃.partialSum 1 = 1 := by
  change (∑ n ∈ range 1, χ₃ (n + 1)) = 1
  simp

@[simp] private theorem chi3_partial_two : χ₃.partialSum 2 = 0 := by
  change (∑ n ∈ range 2, χ₃ (n + 1)) = 0
  rw [sum_range_succ, sum_range_one]
  norm_num [chi3_two]

private theorem partialSum_at_zero : χ₃.partialSum 0 = 0 := χ₃.partialSum_zero

private theorem cyclic_difference_at_zero : χ₃.partialSum 0 - χ₃.partialSum (0 - 1) = χ₃ 0 :=
  χ₃.partialSum_sub chi3_ne_one 0

private theorem primitive_mod_three_frequency_one :
    ZMod.dft χ₃.partialSum 1 =
      χ₃⁻¹ (-1) * gaussSum χ₃ ZMod.stdAddChar / (1 - ZMod.stdAddChar (-1 : ZMod 3)) :=
  χ₃.dft_partialSum chi3_primitive chi3_ne_one 1 (by decide)

-- Direct evaluation also checks the sign of the phase at a nonzero frequency.
private theorem mod_three_frequency_one_value :
    ZMod.dft χ₃.partialSum 1 = ZMod.stdAddChar (-1 : ZMod 3) := by
  rw [ZMod.dft_apply, ← (ZMod.finEquiv 3).toEquiv.sum_comp]
  change (∑ u : Fin 3, ZMod.stdAddChar (-(ZMod.finEquiv 3 u * 1)) •
    χ₃.partialSum (ZMod.finEquiv 3 u)) = _
  rw [Fin.sum_univ_three]
  change ZMod.stdAddChar (0 : ZMod 3) • χ₃.partialSum 0 +
      ZMod.stdAddChar (-1 : ZMod 3) • χ₃.partialSum 1 +
      ZMod.stdAddChar (1 : ZMod 3) • χ₃.partialSum 2 = _
  simp [smul_eq_mul]

-- At zero frequency the actual transform is nonzero and the proposed quotient is zero.
private theorem zero_frequency_counterexample :
    ZMod.dft χ₃.partialSum 0 ≠
      χ₃⁻¹ (-(0 : ZMod 3)) * gaussSum χ₃ ZMod.stdAddChar /
        (1 - ZMod.stdAddChar (-(0 : ZMod 3))) := by
  rw [ZMod.dft_apply_zero, ← (ZMod.finEquiv 3).toEquiv.sum_comp]
  change (∑ u : Fin 3, χ₃.partialSum (ZMod.finEquiv 3 u)) ≠ _
  rw [Fin.sum_univ_three]
  change χ₃.partialSum 0 + χ₃.partialSum 1 + χ₃.partialSum 2 ≠ _
  simp [AddChar.map_zero_eq_one]

-- A principal character can fail the cyclic backward difference at zero.
private theorem principal_character_wraparound_counterexample :
    (1 : DirichletCharacter ℂ 2).partialSum 0 -
      (1 : DirichletCharacter ℂ 2).partialSum (0 - 1) ≠ (1 : DirichletCharacter ℂ 2) 0 := by
  have hone : (1 : DirichletCharacter ℂ 2).partialSum (0 - 1) = 1 := by
    change (∑ n ∈ range 1, (1 : DirichletCharacter ℂ 2) (n + 1)) = 1
    simp
  rw [partialSum_zero, hone, map_zero' _ (by decide : 2 ≠ 1)]
  norm_num
