/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.IsingModel.Onsager.DisorderLine

import Mathlib.Tactic.NormNum

/-!
# Finite-volume disorder-line physics examples

These checks cover zero inverse temperature, the one-site winding seam, a nontrivial local
cut and the two distinct horizontal bonds between the same pair of sites at side length two.
-/

open StatMech.Onsager.SquareLattice
open StatMech.Onsager.SquareLattice.DisorderLine
open scoped symmDiff

example (J : Bond 3 → ℝ) : partition 0 J = 512 := by
  rw [partition_zero_beta]
  norm_num

example (J : Bond 2 → ℝ) (Γ : Finset (Bond 2)) :
    gibbsExpectation 0 J (disorderObservable 0 J Γ) = 1 := by
  have h : disorderObservable 0 J Γ = fun _ => 1 := by
    funext σ
    simp [disorderObservable]
  rw [h, gibbsExpectation_one]

example (β : ℝ) (J : Bond 1 → ℝ) :
    gibbsExpectation β J (disorderObservable β J {((0, 0), false)}) =
      Real.exp (-2 * β * J ((0, 0), false)) := by
  have h : disorderObservable β J {((0, 0), false)} =
      fun _ => Real.exp (-2 * β * J ((0, 0), false)) := by
    funext σ
    exact disorderObservable_self_bond β J _ (Subsingleton.elim _ _) σ
  rw [h, gibbsExpectation_const]

example (β : ℝ) :
    gibbsExpectation β (fun _ : Bond 1 => 1)
      (disorderObservable β (fun _ => 1) {((0, 0), false)}) = Real.exp (-2 * β) := by
  have h : disorderObservable β (fun _ : Bond 1 => 1) {((0, 0), false)} =
      fun _ => Real.exp (-2 * β) := by
    funext σ
    simpa using disorderObservable_self_bond β (fun _ : Bond 1 => 1)
      ((0, 0), false) (Subsingleton.elim _ _) σ
  rw [h, gibbsExpectation_const]

example (β : ℝ) (J : Bond 2 → ℝ) :
    gibbsExpectation β J
      (disorderObservable β J (cut (fun p : IsingSite 2 => decide (p = (0, 0))))) = 1 := by
  have h := gibbsExpectation_disorderObservable_cut β J ∅
    (fun p : IsingSite 2 => decide (p = (0, 0)))
  have hempty : disorderObservable β J ∅ = fun _ => 1 := by
    funext σ
    exact disorderObservable_empty β J σ
  have hcut : (∅ : Finset (Bond 2)) ∆
      cut (fun p : IsingSite 2 => decide (p = (0, 0))) =
      cut (fun p : IsingSite 2 => decide (p = (0, 0))) := by
    ext e
    simp [Finset.mem_symmDiff]
  simpa only [hcut] using h.trans (by rw [hempty, gibbsExpectation_one])

example (J : ℝ) (σ : IsingSite 2 → Bool) :
    J * bondSpin σ ((0, 0), false) + J * bondSpin σ ((1, 0), false) =
      2 * J * spinValue (σ (0, 0)) * spinValue (σ (1, 0)) := by
  have h₀ : endpoint (((0, 0), false) : Bond 2) = (1, 0) := by
    norm_num [endpoint, rightNeighbour]
  have h₁ : endpoint (((1, 0), false) : Bond 2) = (0, 0) := by
    norm_num [endpoint, rightNeighbour]
    decide
  simp only [bondSpin, h₀, h₁]
  ring

#print axioms StatMech.Onsager.SquareLattice.DisorderLine.partition_unit
#print axioms StatMech.Onsager.SquareLattice.DisorderLine.gibbsExpectation_disorderObservable
#print axioms StatMech.Onsager.SquareLattice.DisorderLine.partition_flip_cut
#print axioms StatMech.Onsager.SquareLattice.DisorderLine.gibbsExpectation_disorderObservable_cut
#print axioms StatMech.Onsager.SquareLattice.DisorderLine.gibbsExpectation_disorderObservable_pos
#print axioms StatMech.Onsager.SquareLattice.DisorderLine.disorderObservable_self_bond
#print axioms StatMech.Onsager.SquareLattice.DisorderLine.partition_zero_beta
#print axioms StatMech.Onsager.SquareLattice.DisorderLine.gibbsExpectation_const
