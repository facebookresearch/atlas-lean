/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.BooleanCubeGlobal
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Regression tests for global functions on the p-biased cube -/

namespace BooleanCube

open MeasureTheory StatMech
open scoped BigOperators

local notation "biasedLaw(" p ")" =>
  bernoulliProductMeasure (Subtype.mk (p : ℝ) (le_of_lt (And.left (Subtype.property p))) : NNReal)
    (le_of_lt (And.right (Subtype.property p)))

private noncomputable def quarter : Set.Ioo (0 : ℝ) 1 := ⟨1 / 4, by norm_num⟩
private noncomputable def half : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩

private def bit (x : BoolCube 1) : Bool := x 0
private def notBit (x : BoolCube 1) : Bool := !x 0
private def score (b : Bool) : ℝ := if b then 1 else 0

-- Enumerate both one-bit configurations directly using the existing law's singleton masses.
private theorem integral_one_bit (p : Set.Ioo (0 : ℝ) 1) (f : BoolCube 1 → ℝ) :
    (∫ y : BoolCube 1, f y ∂biasedLaw(p)) = p * f (fun _ => true) + (1 - p) * f (fun _ => false) := by
  let q : NNReal := ⟨p, p.property.1.le⟩
  have hq : q ≤ 1 := p.property.2.le
  change (∫ y : BoolCube 1, f y ∂bernoulliProductMeasure q hq) = _
  have hf : Integrable f (bernoulliProductMeasure q hq) := Integrable.of_finite
  rw [integral_fintype hf]
  let e : BoolCube 1 ≃ Bool := Equiv.funUnique _ _
  calc
    _ = ∑ b : Bool, (if b then (p : ℝ) else 1 - p) * f (fun _ => b) := by
      refine Fintype.sum_equiv e _ _ fun y => ?_
      have hy : (fun _ : Fin 1 => y 0) = y := by
        funext j
        rw [Subsingleton.elim j (0 : Fin 1)]
      change (bernoulliProductMeasure q hq).real {y} • f y =
        (if y 0 then (p : ℝ) else 1 - p) * f (fun _ => y 0)
      rw [hy, bernoulliProductMeasure.real_singleton (p := q) (hp := hq) y,
        Fin.prod_univ_one, bernoulliMeasure_real_singleton q hq (y 0), smul_eq_mul]
      rfl
    _ = _ := by simp [Fintype.univ_bool]

private theorem integral_biased_const {n : ℕ} (p : Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    (∫ _ : BoolCube n, c ∂biasedLaw(p)) = c := by
  let q : NNReal := ⟨p, p.property.1.le⟩
  have hq : q ≤ 1 := p.property.2.le
  change (∫ _ : BoolCube n, c ∂bernoulliProductMeasure q hq) = c
  let _ : IsProbabilityMeasure (bernoulliProductMeasure (E := Fin n) q hq) := inferInstance
  simp

private theorem one_finset_cases (S : Finset (Fin 1)) : S = ∅ ∨ S = {0} := by
  by_cases h : (0 : Fin 1) ∈ S
  · right
    ext j
    simpa [Subsingleton.elim j (0 : Fin 1)]
  · left
    apply Finset.eq_empty_iff_forall_notMem.2
    intro j
    simpa [Subsingleton.elim j (0 : Fin 1)] using h

@[simp] private theorem extendOff_empty_test {n : ℕ} (y : BoolCube n)
    (a : (∅ : Finset (Fin n)) → Bool) : extendOff ∅ y a = y := by
  funext j
  simp [extendOff_apply]

-- The specified bit is overwritten, and the other bit is left alone.
example (y : BoolCube 2) :
    extendOff ({0} : Finset (Fin 2)) y (fun _ => true) 0 = true ∧
      extendOff ({0} : Finset (Fin 2)) y (fun _ => true) 1 = y 1 := by
  simp [extendOff_apply]

-- Fixing `true` decreases the negated bit's measure from 3/4 to zero.
example : IsMeasureGlobal quarter 1 0 notBit := by
  constructor
  intro S _
  rcases one_finset_cases S with rfl | rfl
  · simp
  · simp only [integral_one_bit quarter]
    norm_num [notBit, extendOff_apply, quarter]

-- For the bit itself the exact additive threshold is 3/4, not zero.
example : IsMeasureGlobal quarter 1 (3 / 4) bit := by
  constructor
  intro S _
  rcases one_finset_cases S with rfl | rfl
  · simp only [extendOff_empty_test, le_add_iff_nonneg_right]
    norm_num
  · simp only [integral_one_bit quarter]
    norm_num [bit, extendOff_apply, quarter]

example : ¬ IsMeasureGlobal quarter 1 0 bit := by
  intro h
  have H := h.le_of_card_le {0} (by simp)
  simp only [integral_one_bit quarter] at H
  norm_num [bit, extendOff_apply, quarter] at H

-- Even when r = 0 the empty restriction is checked.
example : ¬ IsMeasureGlobal quarter 0 (-1) (fun _ : BoolCube 0 => false) := by
  intro h
  have H := h.le_of_card_le ∅ (by simp)
  norm_num at H

-- With no fixed coordinates the bit has norm exactly 1/2.
example : IsRestrictionNormGlobal quarter 0 (1 / 2) (score ∘ bit) := by
  constructor
  intro S hS a
  obtain rfl := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
  simp only [extendOff_empty_test, integral_one_bit quarter, Function.comp_apply, bit, score]
  norm_num [quarter]

-- Fixing `false` makes the negated bit the constant 1, which fails the norm bound.
example : ¬ IsRestrictionNormGlobal quarter 1 (9 / 10) (score ∘ notBit) := by
  intro h
  have H := h.le_of_card_le {0} (by simp) (fun _ => false)
  simp only [integral_one_bit quarter] at H
  norm_num [notBit, score, extendOff_apply, quarter] at H

-- At the boundary ε = 1 both singleton assignments satisfy the norm bound.
example : IsRestrictionNormGlobal quarter 1 1 (score ∘ notBit) := by
  constructor
  intro S _ a
  rcases one_finset_cases S with rfl | rfl
  · rw [Real.sqrt_le_iff]
    simp only [extendOff_empty_test, integral_one_bit quarter]
    norm_num [notBit, score, quarter]
  · rw [Real.sqrt_le_iff]
    let b := a ⟨0, by simp⟩
    have hbit (y : BoolCube 1) : notBit (extendOff {0} y a) = !b := by
      simp [notBit, extendOff_apply, b]
    simp only [Function.comp_apply, hbit, integral_biased_const quarter]
    cases b <;> norm_num [score]

example : ¬ IsRestrictionNormGlobal quarter 0 (-1) (fun _ : BoolCube 0 => 0) := by
  intro h
  have H := h.le_of_card_le ∅ (by simp) (fun _ => false)
  norm_num at H

-- Compute the squared indicator moment from the two masses.
example : Real.sqrt (∫ x : BoolCube 1, (score (bit x)) ^ 2 ∂biasedLaw(quarter)) ^ 2 = 1 / 4 := by
  rw [integral_one_bit]
  norm_num [bit, score, quarter]

-- The empty influence is the original second moment, even on a zero-dimensional cube.
example : generalizedInfluence quarter (fun _ : BoolCube 0 => 2) ∅ = 4 := by
  rw [generalizedInfluence_empty, integral_biased_const quarter]
  norm_num

example : generalizedInfluence quarter (score ∘ bit) ∅ = 1 / 4 := by
  rw [generalizedInfluence_empty, integral_one_bit quarter]
  norm_num [bit, score, quarter]

-- A coordinate has its own singleton influence 1 and a different singleton influence 0.
example : generalizedInfluence quarter (fun x : BoolCube 2 => score (x 0)) {0} = 1 := by
  simp only [generalizedInfluence_singleton, Function.update_self, integral_biased_const quarter]
  norm_num [score]

example : generalizedInfluence quarter (fun x : BoolCube 2 => score (x 0)) {1} = 0 := by
  simp [generalizedInfluence_singleton]

-- Check the uniform normalization independently by computing both influences.
example : generalizedInfluence half (score ∘ bit) {0} = 1 := by
  simp only [generalizedInfluence_singleton, Function.comp_apply, bit, Function.update_self,
    integral_biased_const half]
  norm_num [score]

example : boolInfluence (score ∘ bit) 0 = 1 / 4 := by
  rw [boolInfluence_eq_sum_sq]
  have h : ∀ x : BoolCube 1, (score (bit x) - score (bit (flipCoord x 0))) / 2 ^ 1 =
      cubeVal (x 0) / 2 := by
    intro x
    cases hx : x 0 <;> norm_num [bit, score, flipCoord_apply_self, hx]
  rw [← show (𝔼 x : BoolCube 1,
      ((score (bit x) - score (bit (flipCoord x 0))) / 2) ^ 2) =
      ∑ S with (0 : Fin 1) ∈ S, boolFourierCoeff 1 (score ∘ bit) S ^ 2 by
    rw [expect_sq_eq_sum_boolFourierCoeff_sq, Finset.sum_filter]
    simp only [← Function.comp_apply (f := score) (g := bit), boolFourierCoeff_derivative,
      ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)]]
  have hsq (x : BoolCube 1) : ((score (bit x) - score (bit (flipCoord x 0))) / 2) ^ 2 =
      (1 : ℝ) / 4 := by
    rw [← pow_one (2 : ℝ), h]
    cases x 0 <;> norm_num
  simp only [hsq, Fintype.expect_const]

-- A two-coordinate XOR has signed alternating difference -2, so D_{0,1} is -1/2 at p = 1/2.
private def xorScore (x : BoolCube 2) : ℝ := score (xor (x 0) (x 1))

private theorem xorDerivative (p : Set.Ioo (0 : ℝ) 1) (y : BoolCube 2) :
    biasedDerivative p xorScore {0, 1} y = -2 * ((p : ℝ) * (1 - p)) := by
  have h₀ : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h₁ : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty _
  have hσ : Real.sqrt ((p : ℝ) * (1 - p)) ^ 2 = (p : ℝ) * (1 - p) :=
    Real.sq_sqrt (mul_nonneg p.property.1.le (sub_nonneg.mpr p.property.2.le))
  rw [biasedDerivative_insert _ _ h₀]
  simp only [← insert_empty_eq (1 : Fin 2), biasedDerivative_insert _ _ h₁,
    biasedDerivative_empty]
  calc
    _ = -2 * Real.sqrt ((p : ℝ) * (1 - p)) ^ 2 := by
      norm_num [xorScore, score, Function.update_apply]
      ring
    _ = _ := by rw [hσ]

example (y : BoolCube 2) : biasedDerivative half xorScore {0, 1} y = -1 / 2 := by
  rw [xorDerivative]
  norm_num [half]

-- Compute the raw alternating sum by evaluating all four restrictions, without the bridge.
private noncomputable def xorAlternatingSum (y : BoolCube 2) : ℝ :=
  xorScore (extendOff {0, 1} y (fun _ => true)) -
    xorScore (extendOff {0, 1} y (fun i => i.val == 0)) -
    xorScore (extendOff {0, 1} y (fun i => i.val == 1)) +
    xorScore (extendOff {0, 1} y (fun _ => false))

private theorem xorAlternatingSum_eq (y : BoolCube 2) : xorAlternatingSum y = -2 := by
  norm_num [xorAlternatingSum, xorScore, score, extendOff_apply]

private theorem xorRawMoment :
    (∫ y : BoolCube 2, xorAlternatingSum y ^ 2 ∂biasedLaw(quarter)) = 4 := by
  simp only [xorAlternatingSum_eq, integral_biased_const quarter]
  norm_num

private theorem xorDerivativeQuarter (y : BoolCube 2) :
    biasedDerivative quarter xorScore {0, 1} y = -3 / 8 := by
  rw [xorDerivative]
  norm_num [quarter]

private theorem xorNormalizedMoment :
    (∫ y : BoolCube 2, biasedDerivative quarter xorScore {0, 1} y ^ 2 ∂biasedLaw(quarter)) =
      9 / 64 := by
  simp only [xorDerivativeQuarter, integral_biased_const quarter]
  norm_num

-- At p = 1/4 the bridge must use the squared denominator for two coordinates.
example : generalizedInfluence quarter xorScore {0, 1} =
    ∫ y : BoolCube 2, xorAlternatingSum y ^ 2 ∂biasedLaw(quarter) := by
  have hden : ((quarter : ℝ) * (1 - quarter)) ^ ({0, 1} : Finset (Fin 2)).card =
      (3 / 16 : ℝ) ^ 2 := by
    rw [show ({0, 1} : Finset (Fin 2)).card = 2 by decide]
    norm_num [quarter]
  calc
    _ = (∫ y : BoolCube 2, biasedDerivative quarter xorScore {0, 1} y ^ 2 ∂biasedLaw(quarter)) /
          (3 / 16 : ℝ) ^ 2 := by
      simpa only [hden] using generalizedInfluence_eq_derivative quarter xorScore {0, 1}
    _ = _ := by rw [xorNormalizedMoment, xorRawMoment]; norm_num

-- Clients can use both bridges without accessing any model internals.
example : generalizedInfluence half (score ∘ bit) {0} = 4 * boolInfluence (score ∘ bit) 0 :=
  generalizedInfluence_singleton_half half rfl _ _

example (h : IsRestrictionNormGlobal quarter 1 1 (score ∘ notBit)) :
    (∫ y : BoolCube 1, score (notBit (extendOff {0} y (fun _ => false))) ∂biasedLaw(quarter)) ≤ 1 := by
  simpa [score, Function.comp_def] using
    (isRestrictionNormGlobal_indicator_iff quarter 1 (by norm_num : (0 : ℝ) ≤ 1) notBit).1
      h {0} (by simp) (fun _ => false)

end BooleanCube
