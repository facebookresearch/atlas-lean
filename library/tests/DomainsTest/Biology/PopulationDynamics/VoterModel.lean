/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.VoterModel
import Mathlib.Tactic.NormNum

/-! Tests for voter frequencies, spin reversal and the role of the central site. -/

open Domains.Biology.PopulationDynamics.VoterModel

private def cross : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

private def east (z : ℤ × ℤ) : Bool := decide (0 < z.1)

example (ξ : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    frequency cross (fun _ => 1 / 4) ξ x false + frequency cross (fun _ => 1 / 4) ξ x true = 1 := by
  apply frequency_add_frequency
  norm_num [cross]

example : voterRate cross (fun _ => 1 / 4) east (0, 0) = 1 / 4 := by
  norm_num [voterRate, frequency, east, cross]

example : voterRate cross (fun _ => 1 / 4) (fun z => !(east z)) (0, 0) = 1 / 4 := by
  rw [voterRate_compl]
  norm_num [voterRate, frequency, east, cross]

-- Only the neighbour one step east affects this perturbation.
private def copyEast (j : Bool) (η : ↥cross → Bool) : ℝ :=
  if η ⟨(1, 0), by decide⟩ = j then 1 else 0

example : perturbedRate cross (fun _ => 1 / 4) east (0, 0) (1 / 2) copyEast = 3 / 4 := by
  norm_num [perturbedRate, voterRate, frequency, copyEast, east, cross]

example (i : Bool) :
    perturbedRate cross (fun _ => 1 / 4) (fun _ => i) (0, 0) (1 / 2) copyEast = 0 := by
  rw [perturbedRate_const_eq_zero_iff _ _ _ _ _ _ (by norm_num)]
  cases i <;> simp [copyEast]

example : Function.Injective (fun g ξ => perturbedRate cross (fun _ => 1 / 4) ξ 0 1 g) :=
  perturbedRate_injective _ _ _ (by decide) one_ne_zero

-- A rule supported on the singleton central spin is invisible even at positive strength.
private def enlarged : Finset (ℤ × ℤ) := insert 0 cross

private noncomputable def centralOnly (j : Bool) (η : ↥enlarged → Bool) : ℝ := by
  classical
  exact if j = true ∧ η = (fun v => decide (v.val = 0)) then 1 else 0

example : centralOnly true (fun v => decide (v.val = 0)) = 1 := by simp [centralOnly]

example (ξ : ℤ × ℤ → Bool) (x : ℤ × ℤ) (p : ℤ × ℤ → ℝ) :
    perturbedRate enlarged p ξ x (1 / 2) centralOnly = voterRate enlarged p ξ x := by
  have h : ¬ ((!(ξ x)) = true ∧
      (fun v : ↥enlarged => ξ (x + v.val)) = (fun v => decide (v.val = 0))) := by
    rintro ⟨hj, hη⟩
    have hx := congrFun hη ⟨0, by decide⟩
    simp at hx
    simp [hx] at hj
  simp only [perturbedRate, centralOnly, ite_eq_right h, mul_zero, add_zero]
