/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannMultiplier

/-!
# Constant coefficients

For a unit coefficient the sum of the cell pairings weighted by the step
equals the pairing of the reconstructed sequences.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

variable {U : Set (E 3)} {T : ℝ}

private def unitCoeff (U : Set (E 3)) (T : ℝ) : Multiplier U T :=
  ⟨fun _ => 1, memLp_top_const 1⟩

example (G : Grid T) (x v : ℕ → ScalarL2 U) :
    G.h * ∑ i ∈ Finset.range G.count, ⟪(unitCoeff U T).onCell G i (x i), v i⟫ =
      ⟪G.piece x, G.piece v⟫ := by
  have h : (unitCoeff U T).act (G.piece x) = G.piece x := by
    apply Lp.ext
    simpa [unitCoeff] using (unitCoeff U T).act_ae (G.piece x)
  rw [← h, G.inner_piece_eq]
  refine congrArg (G.h * ·) (Finset.sum_congr rfl fun i hi => ?_)
  rw [Multiplier.average_act_piece _ _ (Finset.mem_range.mp hi)]
