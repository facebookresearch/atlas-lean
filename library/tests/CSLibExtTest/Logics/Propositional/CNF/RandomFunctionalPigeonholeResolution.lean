/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.CNF.RandomFunctionalPigeonholeResolution
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.IntervalCases

namespace CSLibExtTest.Logics.Propositional.CNF.RandomFunctionalPigeonholeResolution

open Cslib.Logic.LegacyPL Filter
open MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted
open scoped Asymptotics

/-- Degenerate degree `d > n` makes `graphChoices` empty and assigns probability zero. -/
example (m n d : ℕ) (hm : 0 < m) (h : n < d) :
    longRefutationProbability m n d 1 = 0 := by
  classical
  have hempty : (graphChoices m n d).card = 0 := by
    rw [graphChoices, Fintype.card_piFinset]
    simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Finset.prod_const]
    rw [Nat.choose_eq_zero_of_lt h, zero_pow hm.ne']
  unfold longRefutationProbability
  simp [hempty]

/-- Degenerate `m = 0` gives a single empty graph whose CNF is empty (hence satisfiable, so no
resolution refutation exists) and assigns probability one for any threshold `L`. -/
example (n d : ℕ) (L : ℝ) :
    longRefutationProbability 0 n d L = 1 := by
  classical
  have hcard : (graphChoices 0 n d).card = 1 := by
    simp [graphChoices]
  have hfilter : ((graphChoices 0 n d).filter fun G =>
      ∀ π : List CNFClause, (functionalPigeonholeCNF 0 n G).IsResolutionRefutation π →
        L ≤ (π.length : ℝ)) = graphChoices 0 n d := by
    ext G
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _ π hπ
    exfalso
    have hsat : CNFSat (functionalPigeonholeCNF 0 n G) :=
      ⟨fun _ => false, by simp [functionalPigeonholeCNF]⟩
    exact CNF.not_cnfSat_of_isResolutionRefutation hπ hsat
  unfold longRefutationProbability
  rw [hfilter, hcard]
  simp

/-- On the unique `2`-pigeon, `1`-hole, degree-`1` graph, `functionalPigeonholeCNF 2 1 G` has a
`5`-line resolution refutation, so `longRefutationProbability 2 1 1 6 = 0`. -/
example :
    ∃ (G : Neighbourhoods 2 1) (π : List CNFClause),
      G ∈ graphChoices 2 1 1 ∧
      (functionalPigeonholeCNF 2 1 G).IsResolutionRefutation π ∧
      π.length = 5 := by
  let G : Neighbourhoods 2 1 := fun _ => {0}
  have hG : G ∈ graphChoices 2 1 1 := by
    rw [graphChoices, Fintype.mem_piFinset]
    intro i; simp [G]
  let x0 := edgeVariable 2 1 0 0
  let x1 := edgeVariable 2 1 1 0
  have hxne : x0 ≠ x1 := by decide
  let π : List CNFClause :=
    [[(x0, true)], [(x1, true)], [(x0, false), (x1, false)], [(x1, false)], []]
  have hax0 : [(x0, true)] ∈ functionalPigeonholeCNF 2 1 G := by
    simp [functionalPigeonholeCNF, G, x0]
  have hax1 : [(x1, true)] ∈ functionalPigeonholeCNF 2 1 G := by
    simp [functionalPigeonholeCNF, G, x1]
  have hax2 : [(x0, false), (x1, false)] ∈ functionalPigeonholeCNF 2 1 G := by
    simp only [functionalPigeonholeCNF, List.mem_append, List.mem_flatMap, List.mem_finRange,
      true_and, Finset.mem_toList, List.mem_map, List.mem_filter]
    right
    exact ⟨0, 0, by simp [G], 1, by simp [G], rfl⟩
  refine ⟨G, π, hG, ⟨?_, rfl⟩, rfl⟩
  intro i hi
  have hi5 : i < 5 := hi
  interval_cases i
  · exact Or.inl hax0
  · exact Or.inl hax1
  · exact Or.inl hax2
  · refine Or.inr (Or.inl ⟨x0, [(x0, true)], by simp [π], [(x0, false), (x1, false)], by simp [π],
      by simp, by simp, ?_⟩)
    simp [π, CNFClause.resolvent, hxne.symm]
  · refine Or.inr (Or.inl ⟨x1, [(x1, true)], by simp [π], [(x1, false)], by simp [π],
      by simp, by simp, ?_⟩)
    simp [π, CNFClause.resolvent]

/-- Main theorem instantiated on `m(n) = n + 1`. -/
example :
    (∀ᶠ n in atTop, Nat.clog 2 (n + 1) ≤ n) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (nhds 0) ∧
      Tendsto (fun n : ℕ => longRefutationProbability (n + 1) n (Nat.clog 2 (n + 1))
        (Real.exp (c * (n : ℝ) ^ (1 - ε n)))) atTop (nhds 1)) ∧
    ∀ η : ℝ, 0 < η →
      Tendsto (fun n : ℕ => longRefutationProbability (n + 1) n (Nat.clog 2 (n + 1))
        (Real.exp ((n : ℝ) ^ (1 - η)))) atTop (nhds 1) := by
  refine randomFunctionalPigeonholeResolutionLength (fun n => n + 1) (fun n => Nat.lt_succ_self n) ?_
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hle : ∀ᶠ n : ℕ in atTop,
        0 ≤ Real.log ((n + 1 : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 2 ∧
        Real.log ((n + 1 : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ 2 / Real.log (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 2, hlogn.eventually_ge_atTop 1] with n hn hln1
      have hln_pos : 0 < Real.log (n : ℝ) := by linarith
      have hn2 : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (n + 1 : ℕ) ≤ n ^ 2 := by nlinarith
        exact_mod_cast this
      have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        calc
          Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) hn2
          _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
      refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ (sq_pos_of_pos hln_pos) hln_pos]
      nlinarith
    have hzero : Tendsto (fun n : ℕ => 2 / Real.log (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlogn
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)
  · filter_upwards [eventually_ge_atTop 2] with n hn h0
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact absurd h0 (sq_pos_of_pos hln_pos).ne'

end CSLibExtTest.Logics.Propositional.CNF.RandomFunctionalPigeonholeResolution
