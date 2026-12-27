/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.AutomataNetworks.SymmetricThresholdNetworks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for attractor periods of symmetric threshold Boolean automata networks

* Two nodes that activate each other: a parallel attractor of period `2`, which the theorem
  allows, and a sequential fixed point, as the theorem requires; the parallel and sequential parts
  of the theorem applied to this network.
* A one-way ring of three nodes, a non-symmetric matrix: a parallel attractor of period `3`, and
  one step of a block-sequential mode with a block of two nodes.
* A negative diagonal: one node inhibiting itself oscillates under sequential iteration, and two
  nodes with a symmetric matrix and negative diagonal entries have a sequential attractor of
  period `3`.
-/

open Function Cslib.Computability.AutomataNetworks

namespace CSLibExtTest.Computability.AutomataNetworks

/-! ### Two nodes that activate each other -/

/-- Each of two nodes activates the other with weight `3`. -/
abbrev mutualW : Matrix (Fin 2) (Fin 2) ℝ := !![0, 3; 3, 0]

/-- The thresholds `5 / 2` and `3 / 2`. -/
noncomputable abbrev mutualθ : Fin 2 → ℝ := ![5 / 2, 3 / 2]

lemma mutualW_isSymm : mutualW.IsSymm :=
  Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

lemma parallel_mutual_one_zero :
    parallelMap mutualW mutualθ ![true, false] = ![false, true] := by
  funext i
  fin_cases i <;>
    norm_num [parallelMap, blockSequentialMap, blockUpdate, Finset.piecewise, localRule, potential,
        Fin.sum_univ_two]

lemma parallel_mutual_zero_one :
    parallelMap mutualW mutualθ ![false, true] = ![true, false] := by
  funext i
  fin_cases i <;>
    norm_num [parallelMap, blockSequentialMap, blockUpdate, Finset.piecewise, localRule, potential,
        Fin.sum_univ_two]

-- Under parallel iteration the configurations `(1, 0)` and `(0, 1)` form an attractor of period
-- `2`.
example : minimalPeriod (parallelMap mutualW mutualθ) ![true, false] = 2 := by
  refine minimalPeriod_eq_prime ?_ ?_
  · change parallelMap mutualW mutualθ (parallelMap mutualW mutualθ ![true, false]) = _
    rw [parallel_mutual_one_zero, parallel_mutual_zero_one]
  · intro h
    have := congrFun ((show _ = _ from h).symm.trans parallel_mutual_one_zero) 0
    simp at this

-- Updating node `0` and then node `1` sends `(1, 0)` to `(0, 0)`, which is a fixed point.
example : sequentialMap mutualW mutualθ [0, 1] ![true, false] = ![false, false] := by
  funext i
  fin_cases i <;> norm_num [sequentialMap, blockSequentialMap, blockUpdate, Finset.piecewise,
      localRule, potential, Fin.sum_univ_two]

example : IsFixedPt (sequentialMap mutualW mutualθ [0, 1]) ![false, false] := by
  funext i
  fin_cases i <;> norm_num [sequentialMap, blockSequentialMap, blockUpdate, Finset.piecewise,
      localRule, potential, Fin.sum_univ_two]

-- The theorem applies: every attractor of this sequential mode is a fixed point.
example (x : Fin 2 → Bool) (hx : x ∈ periodicPts (sequentialMap mutualW mutualθ [0, 1])) :
    IsFixedPt (sequentialMap mutualW mutualθ [0, 1]) x :=
  (symmetric_threshold_attractor_periods mutualW mutualθ).2.2 mutualW_isSymm
    (fun i => by fin_cases i <;> simp) [0, 1] x hx

-- The theorem applies: every attractor of the parallel mode has period `1` or `2`.
example (x : Fin 2 → Bool) (hx : x ∈ periodicPts (parallelMap mutualW mutualθ)) :
    minimalPeriod (parallelMap mutualW mutualθ) x = 1 ∨
      minimalPeriod (parallelMap mutualW mutualθ) x = 2 :=
  (symmetric_threshold_attractor_periods mutualW mutualθ).2.1 mutualW_isSymm x hx

/-! ### A one-way ring of three nodes -/

/-- Node `i + 1` is activated by node `i`, modulo `3`: a non-symmetric matrix. -/
abbrev ringW : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- The thresholds `1 / 2`, `2 / 3` and `3 / 4`. -/
noncomputable abbrev ringθ : Fin 3 → ℝ := ![1 / 2, 2 / 3, 3 / 4]

lemma parallel_ring_step₀ :
    parallelMap ringW ringθ ![true, false, false] = ![false, true, false] := by
  funext i
  fin_cases i <;> norm_num [parallelMap, blockSequentialMap, blockUpdate, Finset.piecewise,
      localRule, potential, Fin.sum_univ_three]

lemma parallel_ring_step₁ :
    parallelMap ringW ringθ ![false, true, false] = ![false, false, true] := by
  funext i
  fin_cases i <;> norm_num [parallelMap, blockSequentialMap, blockUpdate, Finset.piecewise,
      localRule, potential, Fin.sum_univ_three]

lemma parallel_ring_step₂ :
    parallelMap ringW ringθ ![false, false, true] = ![true, false, false] := by
  funext i
  fin_cases i <;> norm_num [parallelMap, blockSequentialMap, blockUpdate, Finset.piecewise,
      localRule, potential, Fin.sum_univ_three]

-- Without symmetry the parallel mode has an attractor of period `3`, the rotation of one active
-- node around the ring.
example : minimalPeriod (parallelMap ringW ringθ) ![true, false, false] = 3 := by
  refine minimalPeriod_eq_prime ?_ ?_
  · change parallelMap ringW ringθ (parallelMap ringW ringθ
      (parallelMap ringW ringθ ![true, false, false])) = _
    rw [parallel_ring_step₀, parallel_ring_step₁, parallel_ring_step₂]
  · intro h
    have := congrFun ((show _ = _ from h).symm.trans parallel_ring_step₀) 0
    simp at this

-- A block-sequential mode with a block of two nodes: updating nodes `0` and `1` together and then
-- node `2` sends `(1, 0, 0)` to `(0, 1, 1)`, while the parallel mode sends it to `(0, 1, 0)`.
example :
    blockSequentialMap ringW ringθ [{0, 1}, {2}] ![true, false, false] = ![false, true, true] := by
  funext i
  fin_cases i <;> norm_num [blockSequentialMap, blockUpdate, Finset.piecewise, localRule,
    potential, Fin.sum_univ_three]

/-! ### Negative diagonal entries -/

/-- One node inhibits itself with weight `-1` and has threshold `-1 / 2`. -/
abbrev selfW : Matrix (Fin 1) (Fin 1) ℝ := !![-1]

/-- The threshold `-1 / 2` of the self-inhibiting node. -/
noncomputable abbrev selfθ : Fin 1 → ℝ := ![-1 / 2]

lemma sequential_self_false : sequentialMap selfW selfθ [0] ![false] = ![true] := by
  funext i
  fin_cases i
  norm_num [sequentialMap, blockSequentialMap, blockUpdate, Finset.piecewise, localRule, potential]

lemma sequential_self_true : sequentialMap selfW selfθ [0] ![true] = ![false] := by
  funext i
  fin_cases i
  norm_num [sequentialMap, blockSequentialMap, blockUpdate, Finset.piecewise, localRule, potential]

-- With a negative diagonal entry the sequential mode has an attractor of period `2`.
example : minimalPeriod (sequentialMap selfW selfθ [0]) ![false] = 2 := by
  refine minimalPeriod_eq_prime ?_ ?_
  · change sequentialMap selfW selfθ [0] (sequentialMap selfW selfθ [0] ![false]) = _
    rw [sequential_self_false, sequential_self_true]
  · intro h
    have := congrFun ((show _ = _ from h).symm.trans sequential_self_false) 0
    simp at this

/-- A symmetric matrix with negative diagonal entries `-1` and `-2`. -/
abbrev negW : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, -2]

/-- The thresholds `-1 / 2` and `1 / 2`. -/
noncomputable abbrev negθ : Fin 2 → ℝ := ![-1 / 2, 1 / 2]

lemma negW_isSymm : negW.IsSymm :=
  Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

lemma sequential_neg₀ : sequentialMap negW negθ [0, 1] ![false, false] = ![true, true] := by
  funext i
  fin_cases i <;> norm_num [sequentialMap, blockSequentialMap, blockUpdate, Finset.piecewise,
      localRule, potential, Fin.sum_univ_two]

lemma sequential_neg₁ : sequentialMap negW negθ [0, 1] ![true, true] = ![true, false] := by
  funext i
  fin_cases i <;> norm_num [sequentialMap, blockSequentialMap, blockUpdate, Finset.piecewise,
      localRule, potential, Fin.sum_univ_two]

lemma sequential_neg₂ : sequentialMap negW negθ [0, 1] ![true, false] = ![false, false] := by
  funext i
  fin_cases i <;> norm_num [sequentialMap, blockSequentialMap, blockUpdate, Finset.piecewise,
      localRule, potential, Fin.sum_univ_two]

-- Updating node `0` and then node `1` gives a sequential attractor of period `3` for this
-- symmetric matrix with negative diagonal entries.
example : minimalPeriod (sequentialMap negW negθ [0, 1]) ![false, false] = 3 := by
  refine minimalPeriod_eq_prime ?_ ?_
  · change sequentialMap negW negθ [0, 1] (sequentialMap negW negθ [0, 1]
      (sequentialMap negW negθ [0, 1] ![false, false])) = _
    rw [sequential_neg₀, sequential_neg₁, sequential_neg₂]
  · intro h
    have := congrFun ((show _ = _ from h).symm.trans sequential_neg₀) 0
    simp at this

end CSLibExtTest.Computability.AutomataNetworks
