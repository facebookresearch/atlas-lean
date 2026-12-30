/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.BiparentalMoran
import Mathlib.Tactic.NormNum

/-! # Tests of carrier and ancestry updates in the biparental Moran model -/

open Domains.Biology.PopulationGenetics.BiparentalMoran MeasureTheory
open scoped ENNReal

noncomputable section

private def founders : Finset (Fin (2 : ℕ+)) := {0}

-- The father is replaced: both sites carry the selected allele but only half of the
-- replacement's ancestry at the unlinked locus comes from the initial carrier.
private def gain : Tape 2 := fun _ => (0, 1, 1)

private theorem two_sites : (Finset.univ : Finset (Fin (2 : ℕ+))) = {0, 1} := by decide

example : shares founders (population founders gain 1) = (1, 3 / 4, 0) := by
  have h : (population founders gain 1).carriers = Finset.univ := by decide
  rw [shares, h, Finset.compl_univ, two_sites]
  norm_num [mass, population, replace, founders, gain, Function.update_apply]

-- Swapping parental roles and replacing the father again removes the selected allele.
-- The noncarrier pool retains half a genome from the initial carrier.
private def loss : Tape 2 := fun _ => (1, 0, 0)

example : shares founders (population founders loss 1) = (0, 0, 1 / 4) := by
  have h : (population founders loss 1).carriers = ∅ := by decide
  rw [shares, h, Finset.compl_empty, two_sites]
  norm_num [mass, population, replace, founders, loss, Function.update_apply]

example : HitWithin founders loss 1 (1 / 2) 0 := by
  refine ⟨0, ⟨by change founders.card = 1; decide, fun n _ => Nat.zero_le n⟩, ?_⟩
  norm_num [population, shares, mass, founders]

-- Repeated selfing and self-replacement never changes the carrier set.
example (x ε : ℝ) : ¬ HitWithin founders (fun _ => (0, 0, 0)) 2 x ε := by
  have h (n : ℕ) : (population founders (fun _ => (0, 0, 0)) n).carriers = founders := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [population, replace, ih]; decide
  rintro ⟨n, hn, _⟩
  have he : (population founders (fun _ => (0, 0, 0)) n).carriers.card = 2 := hn.1
  rw [h] at he
  exact (by decide : founders.card ≠ 2) he

example : weight 2 founders (1, 1, 0) = 1 ∧ weight 2 founders (1, 1, 1) = 3 := by
  norm_num [weight, founders]

example {s : ℝ} (hs : 0 < s) (N : ℕ+) : IsProbabilityMeasure (law N hs) := by
  unfold law
  infer_instance

example : LimitDynamics 1 (1 / 2) := explicitSolution (by norm_num) (by norm_num)
