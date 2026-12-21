/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.StreamNetworkStability
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # A stream with one upstream and one downstream patch -/

noncomputable section

open MathlibExt.Biology.Ecology
open StreamNetwork Filter
open scoped Topology

private def stream : StreamNetwork (Fin 2) where
  graph := ⊤
  connected := SimpleGraph.connected_top
  level := Fin.val
  attained i n hn := ⟨⟨n, hn.trans_lt i.isLt⟩, rfl⟩
  step := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.top_adj]
  d := 1
  q := 1
  d_pos := zero_lt_one
  q_pos := zero_lt_one

-- With growth only upstream, downstream density doubles and biomass reaches three.
private theorem upstream : stream.field ![1, 0] 1 ![1, 2] = 0 := by
  funext i
  fin_cases i <;> norm_num [field, movement, rate, stream, Fin.sum_univ_two, SimpleGraph.top_adj]

example : (∑ i, (![1, 2] : Fin 2 → ℝ) i) = ∑ i, stream.profile i := by
  have h := stream.totalBiomass_bound (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two]) zero_lt_one (by intro i; fin_cases i <;> norm_num) upstream
  simpa using (h.2 (by intro i; fin_cases i <;> simp [stream])).2

-- Moving growth downstream halves the equilibrium and gives a strict inequality.
example : stream.field ![0, 1] 1 ![1 / 2, 1] = 0 ∧
    (∑ i, (![1 / 2, 1] : Fin 2 → ℝ) i) < ∑ i, stream.profile i := by
  constructor
  · funext i
    fin_cases i <;> norm_num [field, movement, rate, stream, Fin.sum_univ_two, SimpleGraph.top_adj]
  · norm_num [profile, stream, Fin.sum_univ_two]

-- The attracting basin includes a population initially confined to one of the two patches.
example {x : ℝ → Fin 2 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => stream.field ![1, 0] 1) (Set.Ici 0))
    (h₀ : x 0 = ![0, 1]) : Tendsto x atTop (𝓝 ![1, 2]) := by
  have h := stream.globallyAsymptoticallyStable (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two]) zero_lt_one (by intro i; fin_cases i <;> norm_num) upstream
  apply h.2.1 x hx
  · rw [h₀]
    intro i
    fin_cases i <;> norm_num
  · intro hzero
    simpa [h₀] using congrFun hzero 1
