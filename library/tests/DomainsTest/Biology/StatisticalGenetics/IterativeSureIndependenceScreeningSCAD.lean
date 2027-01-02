/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.IterativeSureIndependenceScreeningSCAD

/-! # Tests for iterative sure independence screening with SCAD -/

open MeasureTheory WantedExt.Biology.IterativeSureIndependenceScreeningSCADWanted

example : scadPenalty 1 3 1 = 1 ∧ scadPenalty 1 3 2 = 7 / 4 ∧
    scadPenalty 1 3 3 = 2 ∧ scadPenalty 1 3 4 = 2 := by
  norm_num [scadPenalty]

example (n p : ℕ) (hn : 2 ≤ n) (hp : n < p) (Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : GeneticModel n p Ω P)
    (X : Matrix (Fin n) (Fin p) ℝ) (ω : Ω)
    (hX : ∀ j, 0 < Real.sqrt
      (MathlibExt.Probability.FiniteProbability.sampleVarUnbiased (fun k => X k j)))
    (q : ℕ) (C : Matrix (Fin n) (Fin q) ℝ) (raw : EuclideanSpace ℝ (Fin n))
    (h : phenotype M X ω = (Submodule.span ℝ
      (Set.range (fun j => WithLp.toLp 2 (fun k => C k j))))ᗮ.starProjection raw)
    (rounds : ℕ) (hr : 0 < rounds) :
    let run := iterativeSureIndependenceScreeningSCAD n p hn hp Ω P M X ω hX _ q C rfl raw h
      1 3 (by norm_num) (by norm_num) (fun _ _ => False) rounds hr (fun _ _ _ _ => (0, 0))
    (∀ k, run.coefficient k = 0) ∧ run.result = (0, 0) := by
  intro run
  refine ⟨fun k => ?_, run.result_eq⟩
  have hs := (run.step k).1
  simp [SupportedOn, screen] at hs
  exact hs
