/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.Phylogenetics.LogNormalRelaxedClocks

/-! # Checks for a two-branch log-normal clock -/

open MeasureTheory ProbabilityTheory Domains.Biology.Phylogenetics
open scoped NNReal

-- The IR contrast does not collapse on branches of zero duration.
example : variance (fun x : Bool → ℝ => x false - x true)
    (Measure.pi fun _ : Bool => gaussianReal (-(1 / 2)) 1) = 2 := by
  have h := logNormal_relaxed_clocks (fun _ : Bool => 0) 1 1 one_pos one_pos
  simpa using h.2.2.1 false true (by decide)

-- At duration two the first half has log variance one, not two.
example : HasLaw (fun z : Bool × Bool → ℝ => Real.exp (-(1 / 2) + z (false, false)))
    (logNormalMeasure (-(1 / 2)) 1) (Measure.pi fun _ : Bool × Bool => gaussianReal 0 1) := by
  have h := logNormal_relaxed_clocks (fun _ : Bool => 2) 1 1 one_pos one_pos
  have hm := h.2.2.2.2.2.2.1 1 one_pos false
  norm_num at hm
  exact hm

-- Sister endpoints include both halves; the conditional log contrast has variance four.
example :
    variance (fun z : Bool × Bool → ℝ =>
      z (false, false) + z (false, true) - (z (true, false) + z (true, true)))
      (Measure.pi fun _ : Bool × Bool => gaussianReal 0 1) = 4 := by
  let s : Finset (Bool × Bool) := {(false, false), (false, true)}
  let t : Finset (Bool × Bool) := {(true, false), (true, true)}
  have h := logNormal_relaxed_clocks (fun _ : Bool => 2) 1 1 one_pos one_pos
  have hc := (h.2.2.2.2.2.2.2.1 1 one_pos s t (by decide)).2.2.2 (by simp [s, t])
  norm_num [s, t] at hc
  exact hc

open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning

-- A two-tip site has the same likelihood after halving rates and doubling ages.
example (Q : Matrix Bool Bool ℝ) (π : Bool → ℝ) :
    let tree := fun M : Bool → Matrix Bool Bool ℝ =>
      Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning.Tree.node
        (M false) (.leaf false) (M true) (.leaf true)
    let obs := fun b : Bool => Pi.single b (1 : ℝ)
    likelihood obs (tree (fun _ => ctmcTransition ((4 : ℝ) • Q) 2)) π =
      likelihood obs (tree (fun _ => ctmcTransition ((2 : ℝ) • Q) 4)) π := by
  intro tree obs
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ :=
    logNormal_relaxed_clocks (fun _ : Bool => 2) 1 1 one_pos one_pos
  have he := (h Q π tree 1 (fun _ => id) (fun _ => 4) 2 (by norm_num)).2.1
  norm_num [Fin.prod_univ_one] at he
  exact he
