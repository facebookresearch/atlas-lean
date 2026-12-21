/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.MaxNashWelfareBinary
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for maximum Nash welfare with binary valuations

Two agents and two goods: agent `0` values both goods, agent `1` only good `0`.

* The rule has an output, and every output is envy-free up to one good and Pareto optimal.
* If agent `0` reports that it values only good `0`, it does not gain: it values every output for
  the report at most as much as every output for the truth.
-/

open MathlibExt.GameTheory.FairDivision.Indivisible

namespace MathlibExtTest.GameTheory.FairDivision.MaxNashWelfareBinary

-- The true valuations, and agent `0`'s report that it values only good `0`.
private def v : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, 0]]
private def v' : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1, 0]]

private theorem hv : IsBinary v := by
  intro i g
  fin_cases i <;> fin_cases g <;> simp [v]

private theorem hv' : IsBinary v' := by
  intro i g
  fin_cases i <;> fin_cases g <;> simp [v']

-- The rule has an output, and its outputs are envy-free up to one good and Pareto optimal.
example : ∃ A, IsMaxNashWelfareTie v A ∧ IsEF1 (onGoods v (valuedGoods v)) A ∧
    IsParetoOptimal (onGoods v (valuedGoods v)) A := by
  obtain ⟨⟨A, hA⟩, hfair, -⟩ := maxNashWelfareTie_fair_groupStrategyproof hv
  exact ⟨A, hA, hfair A hA⟩

-- Agent `0` does not gain by reporting `v'`.
example (A : valuedGoods v → Fin 2) (A' : valuedGoods v' → Fin 2)
    (hA : IsMaxNashWelfareTie v A) (hA' : IsMaxNashWelfareTie v' A') :
    value (onGoods v (valuedGoods v')) A' 0 ≤ value (onGoods v (valuedGoods v)) A 0 := by
  obtain ⟨-, -, hgsp⟩ := maxNashWelfareTie_fair_groupStrategyproof hv
  obtain ⟨j, hj, hle⟩ := hgsp v' hv' {0} (Finset.singleton_nonempty 0) (fun k hk => by
    have hk1 : k = 1 := by
      fin_cases k
      · simp at hk
      · rfl
    subst hk1
    funext g
    fin_cases g <;> simp [v, v']) A A' hA hA'
  rw [Finset.mem_singleton] at hj
  subst hj
  exact hle

end MathlibExtTest.GameTheory.FairDivision.MaxNashWelfareBinary
