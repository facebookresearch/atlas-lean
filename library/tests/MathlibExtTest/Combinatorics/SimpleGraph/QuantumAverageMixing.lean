/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.QuantumAverageMixing
import Mathlib.Combinatorics.SimpleGraph.Star

open SimpleGraph SimpleGraph.QuantumMixing Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
local notation "ad" => LieAlgebra.ad ℚ (Matrix (Fin 4) (Fin 4) ℚ)

-- The claw has eigenvalues ±√3 and a repeated zero. All verification below is rational.
private abbrev claw := starGraph (0 : Fin 4)
private def vertex (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℚ := diagonal (Pi.single j 1)
private def trial (j : Fin 4) :=
  correction (claw.adjMatrix ℚ) (vertex j) [0, 5 / 12, 0, -1 / 36]
private def projected (j : Fin 4) := vertex j - ad (claw.adjMatrix ℚ) (trial j)
private lemma commutes : ∀ j, claw.adjMatrix ℚ * projected j = projected j * claw.adjMatrix ℚ := by
  decide +kernel
private lemma entries : ∀ i j : Fin 4, projected j i i = if i = j then 1 / 2 else 1 / 6 := by
  decide +kernel

example (i j : Fin 4) : average claw i j = if i = j then 1 / 2 else 1 / 6 := by
  rw [column_certificate claw j (trial j) (commutes j) i]
  change (projected j i i : ℝ) = _; rw [entries]; split_ifs <;> norm_num

-- The complete-graph formula of Coutinho–Godsil–Guo–Zhan (2018), p. 3, gives this table.
-- K4 has the same vertex set but a three-dimensional eigenspace at −1. Its off-diagonal
-- average is 1/8 rather than the claw's 1/6; neither average is the uniform matrix.
private abbrev K : SimpleGraph (Fin 4) := ⊤
private def completeTrial (j : Fin 4) := correction (K.adjMatrix ℚ) (vertex j) [0, 1 / 16]
private def completeState (j : Fin 4) := vertex j - ad (K.adjMatrix ℚ) (completeTrial j)
example (i j : Fin 4) : average K i j = if i = j then 5 / 8 else 1 / 8 := by
  have ok : ∀ j, K.adjMatrix ℚ * completeState j = completeState j * K.adjMatrix ℚ := by
    decide +kernel
  have table : ∀ i j : Fin 4, completeState j i i = if i = j then 5 / 8 else 1 / 8 := by
    decide +kernel
  rw [column_certificate K j (completeTrial j) (ok j) i]; change (completeState j i i : ℝ) = _
  rw [table]; split_ifs <;> norm_num

example : Filter.Tendsto
    (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, Complex.normSq (transfer claw t 1 2))
    Filter.atTop (nhds (1 / 6)) := by
  have avg := column_certificate claw 2 (trial 2) (commutes 2) 1
  have eq : average claw 1 2 = 1 / 6 := avg.trans (by
    change (projected 2 1 1 : ℝ) = _; rw [entries]; norm_num)
  rw [← eq]; exact time_average claw 1 2
