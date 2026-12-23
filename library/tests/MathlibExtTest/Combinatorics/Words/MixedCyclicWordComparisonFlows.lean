/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.MixedCyclicWordComparisonFlows
public meta import MathlibExt.Combinatorics.Words.MixedCyclicWordComparisonFlows

import Mathlib.Tactic
open TourMix
private def r : Fin 3 → ℕ := ![0,1,2]
private def s : Fin 3 → ℕ := ![0,2,1]
private noncomputable def a : Fin 3 → ℝ := ![0,1/4,3/4]
private noncomputable def b : Fin 3 → ℝ := ![0,3/4,1/4]
private noncomputable def A : Fin 3 → ℝ := ![0,3/10,3/4]
private noncomputable def B : Fin 3 → ℝ := ![0,13/20,1/4]
example (i j : Fin 3) : readout (2/3) r s a b i j=readout (2/3) r s A B i j := by
  fin_cases i <;> fin_cases j <;> norm_num [readout,r,s,a,b,A,B,Matrix.cons_val_succ]
-- After a cut at 1, the order of 0 and 2 is reversed.
example : rotated 1 0 2 = 0 := by norm_num [rotated]
example : rotated 1 2 0 = 1 := by norm_num [rotated]
-- A route through one intermediate name costs the sum of its two legs.
example (c : Fin 3 → Fin 3 → ℝ) : cost c 0 2 [1] = c 0 1 + c 1 2 := by simp [cost]
