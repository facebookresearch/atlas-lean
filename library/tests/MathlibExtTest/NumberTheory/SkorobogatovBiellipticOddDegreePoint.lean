/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SkorobogatovBiellipticOddDegreePoint
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

open Polynomial
open MathlibExt.NumberTheory.SkorobogatovBiellipticOddDegreePoint

noncomputable section

private def f : ℚ[X] := X ^ 3 + X + 1
private def x : ℚ[X] := X ^ 2 + 1
private def y : ℚ[X] := 3357 * X ^ 2 - 2133 * X + 4851
private def z : ℚ[X] := 2826 * X ^ 2 - 2025 * X + 4158
private def t : ℚ[X] := -42 * X ^ 2 + 24 * X - 54
private def g : ℚ[X] := 3 * (t ^ 4 - 54 * t ^ 2 - 117 * t - 243)

-- Long division gives the same quadratic remainder on all three sides of Creutz's equations.
private def remainder : ℚ[X] := 119199033 - 55496016 * X + 81345870 * X ^ 2

private theorem f_monic : f.Monic := by
  rw [f, add_assoc]
  exact monic_X_pow_add (by compute_degree!)

private theorem f_degree : f.degree = 3 := by
  unfold f
  compute_degree!

private theorem remainder_mod : remainder %ₘ f = remainder := by
  apply (modByMonic_eq_self_iff f_monic).2
  rw [f_degree]
  unfold remainder
  compute_degree!

example : ((x ^ 2 + 1) * y ^ 2) %ₘ f = remainder := by
  rw [← remainder_mod]
  apply modByMonic_eq_of_dvd_sub f_monic
  refine ⟨-72134631 + 86241915 * X - 46284777 * X ^ 2 + 48388752 * X ^ 3 -
    14320962 * X ^ 4 + 11269449 * X ^ 5, ?_⟩
  unfold f x y remainder
  ring

example : ((x ^ 2 + 2) * z ^ 2) %ₘ f = remainder := by
  rw [← remainder_mod]
  apply modByMonic_eq_of_dvd_sub f_monic
  refine ⟨-67332141 + 72308457 * X - 36271476 * X ^ 2 + 35587917 * X ^ 3 -
    11445300 * X ^ 4 + 7986276 * X ^ 5, ?_⟩
  unfold f x z remainder
  ring

example : g %ₘ f = remainder := by
  rw [← remainder_mod]
  apply modByMonic_eq_of_dvd_sub f_monic
  refine ⟨-94144032 + 104701896 * X - 77266224 * X ^ 2 + 56963088 * X ^ 3 -
    21337344 * X ^ 4 + 9335088 * X ^ 5, ?_⟩
  unfold f g t remainder
  ring

-- Check the two rescaled affine equations directly: each side is reduced independently.
private def rescaledYRemainder : ℚ[X] := 375239952 - 174695049 * X + 256040919 * X ^ 2
private def rescaledZRemainder : ℚ[X] := 494438985 - 230191065 * X + 337386789 * X ^ 2

private theorem rescaledYRemainder_mod : rescaledYRemainder %ₘ f = rescaledYRemainder := by
  apply (modByMonic_eq_self_iff f_monic).2
  rw [f_degree]
  unfold rescaledYRemainder
  compute_degree!

private theorem rescaledZRemainder_mod : rescaledZRemainder %ₘ f = rescaledZRemainder := by
  apply (modByMonic_eq_self_iff f_monic).2
  rw [f_degree]
  unfold rescaledZRemainder
  compute_degree!

example : (((x ^ 2 + 1) * y) ^ 2) %ₘ f = rescaledYRemainder := by
  rw [← rescaledYRemainder_mod]
  apply modByMonic_eq_of_dvd_sub f_monic
  refine ⟨-281111148 + 373028733 * X - 292334832 * X ^ 2 + 350607204 * X ^ 3 -
    193346109 * X ^ 4 + 205558317 * X ^ 5 - 74926701 * X ^ 6 + 70927650 * X ^ 7 -
    14320962 * X ^ 8 + 11269449 * X ^ 9, ?_⟩
  unfold f x y rescaledYRemainder
  ring

example : (g * (x ^ 2 + 1)) %ₘ f = rescaledYRemainder := by
  rw [← rescaledYRemainder_mod]
  apply modByMonic_eq_of_dvd_sub f_monic
  refine ⟨-325129950 + 409948695 * X - 398316528 * X ^ 2 + 404675838 * X ^ 3 -
    291351168 * X ^ 4 + 237298248 * X ^ 5 - 119940912 * X ^ 6 + 75633264 * X ^ 7 -
    21337344 * X ^ 8 + 9335088 * X ^ 9, ?_⟩
  unfold f g t x rescaledYRemainder
  ring

example : (((x ^ 2 + 2) * z) ^ 2) %ₘ f = rescaledZRemainder := by
  rw [← rescaledZRemainder_mod]
  apply modByMonic_eq_of_dvd_sub f_monic
  refine ⟨-338838309 + 417470274 * X - 298974726 * X ^ 2 + 332726535 * X ^ 3 -
    174210993 * X ^ 4 + 167443119 * X ^ 5 - 59162076 * X ^ 6 + 51560469 * X ^ 7 -
    11445300 * X ^ 8 + 7986276 * X ^ 9, ?_⟩
  unfold f x z rescaledZRemainder
  ring

example : (g * (x ^ 2 + 2)) %ₘ f = rescaledZRemainder := by
  rw [← rescaledZRemainder_mod]
  apply modByMonic_eq_of_dvd_sub f_monic
  refine ⟨-419273982 + 514650591 * X - 475582752 * X ^ 2 + 461638926 * X ^ 3 -
    312688512 * X ^ 4 + 246633336 * X ^ 5 - 119940912 * X ^ 6 + 75633264 * X ^ 7 -
    21337344 * X ^ 8 + 9335088 * X ^ 9, ?_⟩
  unfold f g t x rescaledZRemainder
  ring

example : Module.finrank ℚ (AdjoinRoot f) = 3 := by
  have hd : f.natDegree = 3 := by
    unfold f
    compute_degree!
  exact (AdjoinRoot.powerBasis' f_monic).finrank.trans hd

example : skorobogatovSurfaceOddDegreePoint := skorobogatovSurfaceOddDegreePoint_holds
