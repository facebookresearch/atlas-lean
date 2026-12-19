/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ThreePrizeSharing
import Mathlib.Tactic

open Convexity MathlibExt.GameTheory.ThreePrizeSharing MathlibExt.GameTheory.LemkeHowsonWanted

namespace MathlibExtTest.ThreePrizeSharing

-- For l=3 and s=2 the printed extra lower bound is 8/5. Both 17/10 and 19/10 exceed it,
-- but the third prize enters the symmetric lottery only above 9/5.
private noncomputable abbrev MatrixAt (t : ℝ) := share ![(3 : ℝ), 2, t]

example (t : ℝ) (ht : 8 / 5 < t) (hupper : t ≤ 9 / 5) :
    ∃ p : StdSimplex ℝ (Fin 3), IsBimatrixNash (MatrixAt t) (Function.swap (MatrixAt t)) p p ∧
      p.weights 0 = 4 / 5 ∧ p.weights 1 = 1 / 5 ∧ p.weights 2 = 0 := by
  obtain ⟨p, eq, w⟩ := symmetric_lottery (l := 3) (s := 2) (by linarith : 0 < t)
    (by linarith) (by norm_num) (by norm_num)
  have bound : t ≤ 3 * (3 : ℝ) * 2 / (2 * (3 + 2)) := by linarith
  refine ⟨p, (eq p).mpr rfl, ?_⟩
  simp only [bound, ite_true] at w
  norm_num [w]

example : ∃ p : StdSimplex ℝ (Fin 3),
    IsBimatrixNash (MatrixAt (19/10)) (Function.swap (MatrixAt (19/10))) p p ∧
      p.weights 0 = 24 / 31 ∧ p.weights 1 = 5 / 31 ∧ p.weights 2 = 2 / 31 := by
  obtain ⟨p, eq, w⟩ := symmetric_lottery (l := 3) (s := 2) (t := 19 / 10) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨p, (eq p).mpr rfl, ?_⟩
  norm_num [w]

-- A pair splitting the largest prize is not a pure equilibrium even at the support boundary.
example : ¬ IsBimatrixNash (MatrixAt (9/5)) (Function.swap (MatrixAt (9/5)))
    (.single 0) (.single 0) := by
  rw [pure_pairs (t := 9 / 5) (s := 2) (l := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]; decide

end MathlibExtTest.ThreePrizeSharing
