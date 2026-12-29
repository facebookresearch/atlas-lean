/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.DiploidTwoLocusViability
import Mathlib.Tactic.Ring

open Domains.Biology.PopulationGenetics
open MathlibExt.Biology.PopulationGenetics Linkage Selection
open WantedExt.Biology.DriveResistanceTransmissionWanted

-- If either locus is homozygous, switching homologues just permutes the two possible outputs.
example (r : ℝ) (i j g : Bool × Bool) (h : i.1 = j.1 ∨ i.2 = j.2) :
    gameteOutput r 0 (i, j) g = ((if i = g then 1 else 0) + (if j = g then 1 else 0)) / 2 := by
  obtain ⟨a, b⟩ := i
  obtain ⟨c, d⟩ := j
  change a = c ∨ b = d at h
  rcases h with rfl | rfl <;>
    simp [gameteOutput, firstHomologueProbability] <;> split_ifs <;> ring

-- AB/ab and Ab/aB reverse the roles of the parental and recombinant pairs.
example (r : ℝ) (g : Bool × Bool) :
    gameteOutput r 0 ((true, true), (false, false)) g =
      (if g.1 = g.2 then (1 - r) / 2 else r / 2) ∧
    gameteOutput r 0 ((true, false), (false, true)) g =
      (if g.1 = g.2 then r / 2 else (1 - r) / 2) := by
  obtain ⟨a, b⟩ := g
  cases a <;> cases b <;> constructor <;>
    norm_num [gameteOutput, firstHomologueProbability] <;> ring

-- With only the two double heterozygotes viable and free recombination, AB has mass 1/4.
example :
    let x : Bool × Bool → ℝ := fun i => if i.1 = i.2 then 1 / 2 else 0
    let w : Bool × Bool → Bool × Bool → ℝ := fun i j =>
      if i.1 ≠ j.1 ∧ i.2 ≠ j.2 then 1 else 0
    transmittedGametes (1 / 2) 0 (fun z => x z.1 * x z.2 * w z.1 z.2 / diploidMeanFitness x w)
      (true, true) = 1 / 4 := by
  intro x w
  have hs : ∀ i j, w i j = w j i := by intro i j; simp only [w, ne_comm]
  have hm : diploidMeanFitness x w = 1 / 2 := by norm_num [diploidMeanFitness, sum_four, x, w]
  have h := diploidTwoLocusViability.1 x w 1 (1 / 2)
    ⟨by intro i; unfold x; split <;> norm_num, by norm_num [sum_four, x],
      by intro i j; unfold w; split <;> norm_num, hs, by norm_num [w], by norm_num [w],
      by norm_num, le_rfl, by rw [hm]; norm_num⟩
  refine (h.1 (true, true)).trans ?_
  rw [hm]
  norm_num [sum_four, x, w, linkageDiseq]
