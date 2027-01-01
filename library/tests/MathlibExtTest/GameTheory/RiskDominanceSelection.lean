/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RiskDominanceSelection
import MathlibExt.Probability.MarkovChain.EhrenfestUrn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for rare mistakes and the risk-dominant convention

* Stag hunt with Hare as $A$ ($a = b = 3$, $c = 0$, $d = 4$): the threshold is $1$ for $N = 3$,
  the normalized weights tend to the point mass at all-Hare for every $N \ge 3$, and for $N = 2$
  the threshold is $1$ and the limit puts one half on each convention.
* Stag hunt with Stag as $A$ ($a = 4$, $b = 0$, $c = 3$, $d = 3$): the normalized weights tend to
  the point mass at all-Hare, the count $0$ of players of Stag, for every $N \ge 4$.
* One player: the threshold is $0$ for all payoffs, and the limit is the point mass at all-$A$.
* For $\varepsilon = 1$ the normalized weights are the binomial law with parameter $1/2$ of the
  Ehrenfest urn.
* For $N = 2$, $m = 1$ and $\varepsilon = 1/2$ the normalized weights are $(3/8, 1/4, 3/8)$.

The examples for every $N \ge 3$ and every $N \ge 4$ take these bounds on $N$ as hypotheses;
every other hypothesis is proved.
-/

open Filter Topology MathlibExt.GameTheory.RiskDominanceSelection

namespace MathlibExtTest.GameTheory.RiskDominanceSelection

/-- In the stag hunt with Hare as $A$ and three players, $B$ is strictly better only when no other
player plays $A$: the threshold is $1$. -/
theorem threshold_stagHunt_three : threshold 3 3 0 4 3 = 1 := by
  unfold threshold
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, h⟩
    interval_cases k
    · rfl
    all_goals norm_num at h
  · rintro rfl
    norm_num

/-- In the stag hunt with Hare as $A$, for every $N \ge 3$ the normalized weights tend to the
point mass at all-Hare as $\varepsilon \to 0^+$. -/
theorem hare_selected (N : ℕ) (hN : 3 ≤ N) :
    Tendsto (stationaryLaw N (threshold 3 3 0 4 N)) (𝓝[>] 0) (𝓝 (Pi.single (Fin.last N) 1)) :=
  (riskDominant_selected (by norm_num) N).2.1 (by norm_num) (by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)

/-- In the stag hunt with Hare as $A$ and two players, the threshold is $1$. -/
theorem threshold_stagHunt_two : threshold 3 3 0 4 2 = 1 := by
  unfold threshold
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, h⟩
    interval_cases k
    · rfl
    · norm_num at h
  · rintro rfl
    norm_num

/-- In the stag hunt with Hare as $A$ and two players, the limit puts one half on all-Stag and one
half on all-Hare. -/
theorem stagHunt_two_tie :
    Tendsto (stationaryLaw 2 (threshold 3 3 0 4 2)) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) • (Pi.single 0 1 + Pi.single (Fin.last 2) 1))) := by
  rw [threshold_stagHunt_two]
  exact (tendsto_stationaryLaw 2 1).2.2 rfl

/-- In the stag hunt with Stag as $A$, for every $N \ge 4$ the normalized weights tend to the point
mass at the count $0$ of players of Stag, all-Hare, as $\varepsilon \to 0^+$. -/
theorem stag_as_A_hare_selected (N : ℕ) (hN : 4 ≤ N) :
    Tendsto (stationaryLaw N (threshold 4 0 3 3 N)) (𝓝[>] 0) (𝓝 (Pi.single 0 1)) :=
  (riskDominant_selected (by norm_num) N).2.2 (by norm_num) (by
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)

/-- A lone player meets nobody: for all payoffs the threshold is $0$. -/
theorem threshold_one (a b c d : ℝ) : threshold a b c d 1 = 0 := by
  unfold threshold
  rw [Finset.card_eq_zero]
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
  intro hk
  interval_cases k
  norm_num

/-- With one player, for all payoffs, the normalized weights of the threshold tend to the point
mass at all-$A$ as $\varepsilon \to 0^+$. -/
theorem lone_player_selects_A (a b c d : ℝ) :
    Tendsto (stationaryLaw 1 (threshold a b c d 1)) (𝓝[>] 0) (𝓝 (Pi.single (Fin.last 1) 1)) := by
  rw [threshold_one]
  exact (tendsto_stationaryLaw 1 0).1 (by norm_num)

/-- For $\varepsilon = 1$ the normalized weights are the binomial law with parameter $1/2$ of the
Ehrenfest urn, for all $N$ and $m$. -/
theorem stationaryLaw_one (N m : ℕ) :
    stationaryLaw N m 1 = (ProbabilityTheory.EhrenfestUrn.binomialLaw N).val := by
  funext z
  simp only [stationaryLaw, stationaryWeight]
  norm_num
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => N.choose i) (N + 1),
    Nat.sum_range_choose]
  simp [ProbabilityTheory.EhrenfestUrn.binomialLaw, ProbabilityTheory.binomProbHalf]

/-- For $N = 2$, $m = 1$ and $\varepsilon = 1/2$ the normalized weights are
$(3/8, 1/4, 3/8)$. -/
theorem stationaryLaw_example : stationaryLaw 2 1 (1 / 2) = ![3 / 8, 1 / 4, 3 / 8] := by
  funext z
  simp only [stationaryLaw, stationaryWeight, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases z <;> norm_num

end MathlibExtTest.GameTheory.RiskDominanceSelection
