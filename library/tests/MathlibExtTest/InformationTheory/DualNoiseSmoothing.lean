/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DualNoiseSmoothing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Smoothing is not a test of decodability

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problems 5.3–5.4, p. 160; the affine example and its Fourier phase, unequal biases and decoder are local diagnostics, not examples stated in the exercises.
-/

open InformationTheory.DualNoise Finset
private abbrev W := Fin 2 → ZMod 2
-- Only the first coordinate carries a message bit.
private def axisCode : Submodule (ZMod 2) W where
  carrier := {x | x 1 = 0}
  zero_mem' := rfl
  add_mem' := fun {a b} ha hb ↦ by change a 1 + b 1 = 0; rw [ha,hb,add_zero]
  smul_mem' := fun r x hx ↦ by change r * x 1 = 0; rw [hx,mul_zero]
private abbrev freq : W := ![0, 1]
private lemma dual_set : dual axisCode = {0, freq} := by
  classical
  ext a; simp only [dual, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro h; have H := h ⟨![1,0],rfl⟩; simp [Fin.sum_univ_two] at H
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (a 1) with e | e
    · left; funext j; fin_cases j <;> simp_all
    · right; funext j; fin_cases j <;> simp_all
  · rintro (rfl|rfl) c
    · simp
    · simpa [Fin.sum_univ_two] using (show c.val 1 = 0 from c.property)

-- The shifted affine line has negative second-coordinate bias -1/2, and chi-square 1/4.
-- Its first-coordinate flip rate can be anything and does not enter either result.
example (t : ℝ) : walsh (mass axisCode freq ![t,1/4]) freq = -(1/2) ∧
    chiSquare (mass axisCode freq ![t,1/4]) = 1/4 := by
  have nz : freq ≠ 0 := by decide
  have supp : (univ.filter fun i ↦ freq i ≠ 0) = {1} := by decide
  constructor
  · rw [coefficient,dual_set]; norm_num [chi,Fin.sum_univ_two,supp]
  · rw [squared_bias,dual_set]; norm_num [supp,nz,Ne.symm nz]

-- Fair noise in the second coordinate makes the joint output exactly uniform. Yet with
-- no first-coordinate noise the first bit of the received word recovers the sent word.
example : (∀ y, mass axisCode 0 ![0,1/2] y = 1/4) ∧
    ∀ c : axisCode, ∀ y : W, 0 < noise ![0,1/2] (y-c.val) → ![y 0,0] = c.val := by
  constructor
  · apply (by norm_num : (1:ℝ)/2^2 = 1/4) ▸ (uniform_iff axisCode 0 ![0,1/2]).mpr ?_
    intro a ha hn; rw [dual_set] at ha; have h : a = freq := (by simpa [hn] using ha)
    subst a; exact ⟨1,by decide,rfl⟩
  · intro c y h; have hz : c.val 1 = 0 := c.property
    have eq : y 0 = c.val 0 := by
      by_contra ne; simp [noise,Fin.prod_univ_two,Pi.sub_apply,sub_ne_zero.mpr ne] at h
    funext i; fin_cases i <;> simp_all
