/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TorusFrequencyWalk
import Mathlib.Tactic

/-! # Multiplicities and displaced modes on small tori

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, pp. 103–104; the following finite checks of the listed generators, spectral weights and reversal are local calculations.
-/

open Combinatorics.TorusWalk Finset

-- At the origin the identity, shear and rotation all return to the start. In modulus one
-- the translations return there as well. Counting distinct neighbors would give one loop.
example : multiplicity false (0 : Torus 5) 0 = 3 ∧ multiplicity false (0 : Torus 1) 0 = 5 := by
  decide

-- The shear takes (1,2) to frequency (3,2) modulo five, but its inverse does not.
example : let f := mode ((1, 2) : Torus 5)
    coeff (walk false f) (3, 2) = 1 / 5 ∧ coeff (walk true f) (3, 2) = 0 := by
  intro f; constructor
  · rw [(frequency_step f 3 2).1]; simp (config := { decide := true }) [f, coeff_mode]
  · rw [(frequency_step f 3 2).2]; simp (config := { decide := true }) [f, coeff_mode]

private lemma sign_two : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have h : (∑ x : ZMod 2, ZMod.stdAddChar ((1 : ZMod 2) * x)) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 2 (by decide : (1 : ZMod 2) ≠ 0))
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide] at h
  simp [AddChar.map_zero_eq_one] at h; linear_combination h

-- The sheared frequency equals the input for (1,0), but not for (0,1).
example : 25 * energy (walk false (mode ((1, 0) : Torus 2))) = 5 ∧
    25 * energy (walk false (mode ((0, 1) : Torus 2))) = 3 := by
  constructor
  · rw [(mode_energy 1 0 (by decide)).2.1]; norm_num [sign_two, AddChar.map_zero_eq_one]
  · rw [(mode_energy 0 1 (by decide)).2.1]; norm_num [sign_two, AddChar.map_zero_eq_one]

private lemma quarter : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
  have h := ZMod.stdAddChar_coe (N := 4) 1
  push_cast at h
  rw [h, show 2 * ↑Real.pi * Complex.I * 1 / 4 = ↑Real.pi / 2 * Complex.I by ring]
  exact Complex.exp_pi_div_two_mul_I

private lemma quarter_neg : ZMod.stdAddChar (-1 : ZMod 4) = -Complex.I := by
  rw [AddChar.map_neg_eq_conj, quarter, Complex.conj_I]

-- Modulus four, input mode (1,0): the shear keeps the frequency, so the same-frequency
-- coefficient is (3+i)/5 forward and (3-i)/5 backward; the rotation sends the mode to (0,3)
-- forward and to (0,1) backward, each with coefficient 1/5.
example : let f := mode ((1, 0) : Torus 4)
    coeff (walk false f) (1, 0) = (3 + Complex.I) / 5 ∧
    coeff (walk true f) (1, 0) = (3 - Complex.I) / 5 ∧
    coeff (walk false f) (0, 3) = 1 / 5 ∧ coeff (walk true f) (0, 1) = 1 / 5 := by
  intro f
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(frequency_step f 1 0).1]
    simp (config := { decide := true }) [f, coeff_mode, quarter, AddChar.map_zero_eq_one]; ring
  · rw [(frequency_step f 1 0).2]
    simp (config := { decide := true }) [f, coeff_mode, quarter_neg, AddChar.map_zero_eq_one]
    ring
  · rw [(frequency_step f 0 3).1]; simp (config := { decide := true }) [f, coeff_mode]
  · rw [(frequency_step f 0 1).2]; simp (config := { decide := true }) [f, coeff_mode]

-- Modulus two, input mode (1,1): the rotation returns to (1,1) and cancels the stay and
-- translation terms there, and the outgoing energy is 1/25.
example : let f := mode ((1, 1) : Torus 2)
    coeff (walk false f) (1, 1) = 0 ∧ energy (walk false f) = 1 / 25 := by
  intro f; constructor
  · rw [(frequency_step f 1 1).1]
    simp (config := { decide := true }) [f, coeff_mode, sign_two]
  · have h := (mode_energy (M := 2) 1 1 (by decide)).2.1
    split_ifs at h with hc
    · norm_num [sign_two] at h; linarith
    · exact absurd (Or.inr (by decide)) hc

-- Modulus one: the ten darts at the only vertex are all loops, and the doubled walk is the
-- identity operator.
example (f : Torus 1 → ℂ) (x : Torus 1) :
    (tenPort 1).adjMatrix x x = 10 ∧ (walk false f x + walk true f x) / 2 = f x := by
  have hm (r : Bool) : multiplicity r x x = 5 := by
    have := (regular r x).2.1; rwa [Fintype.sum_subsingleton _ x] at this
  obtain ⟨-, -, hA, hW⟩ := doubled f x x
  refine ⟨by rw [hA, hm, hm]; norm_num, ?_⟩
  rw [hW, Fintype.sum_subsingleton _ x, hA, hm, hm]; push_cast; ring
