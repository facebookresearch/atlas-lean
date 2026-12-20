/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.DifferenceBoundMatrixClosure
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Cslib.StaticAnalysis

open Cslib.Algorithms.Lean.FloydWarshall

/-! ### Integer bounds -/

/-- The bounds `x₀ - x₀ ≤ 4`, `x₁ - x₀ ≤ 2`, `x₂ - x₁ ≤ 3` and `x₀ - x₂ ≤ -4`; every other
entry is `⊤`. The cycle `0 → 1 → 2 → 0` weighs `1`. -/
private def chain : Matrix (Fin 3) (Fin 3) (WithTop ℤ) :=
  !![4, 2, ⊤; ⊤, ⊤, 3; ((-4 : ℤ) : WithTop ℤ), ⊤, ⊤]

/-- The least path weights of `chain`, with `0` on the diagonal. -/
private def chainClosure : Matrix (Fin 3) (Fin 3) (WithTop ℤ) :=
  !![0, 2, 5; ((-1 : ℤ) : WithTop ℤ), 0, 3; ((-4 : ℤ) : WithTop ℤ), ((-2 : ℤ) : WithTop ℤ), 0]

-- The assignment `(0, 2, 4)` satisfies the bounds of both matrices.
private theorem mem_dbmDomain_chain : ![0, 2, 4] ∈ dbmDomain chain :=
  mem_dbmDomain.2 fun i j => by fin_cases i <;> fin_cases j <;> decide

private theorem mem_dbmDomain_chainClosure : ![0, 2, 4] ∈ dbmDomain chainClosure :=
  mem_dbmDomain.2 fun i j => by fin_cases i <;> fin_cases j <;> decide

-- The update through pivot `1` bounds `x₂ - x₀` by the detour `2 + 3`, resets the diagonal bound
-- `4` to `0`, keeps `-4`, whose detour is absent, and leaves `x₀ - x₁` unbounded.
example : dbmClosureStep 1 chain 0 2 = 5 ∧ dbmClosureStep 1 chain 0 0 = 0 ∧
    dbmClosureStep 1 chain 2 0 = ((-4 : ℤ) : WithTop ℤ) ∧ dbmClosureStep 1 chain 1 0 = ⊤ := by
  decide

-- Figure 7 on `chain`: the pivots `0`, `1`, `2`, in this order, give `chainClosure`.
private theorem foldl_chain :
    (List.finRange 3).foldl (fun b k => dbmClosureStep k b) chain = chainClosure := by
  decide

-- The theorem identifies `chainClosure` as the normal form of `chain`, whose least weights of
-- paths from `0` to `2` and from `1` to `0` are `5` (along `[0, 1, 2]`) and `-1`.
example : NoNegativeCycle chain ∧ IsDBMNormalForm chain chainClosure ∧
    IsStageShortestPathWeight chain 3 0 2 5 ∧
    IsStageShortestPathWeight chain 3 1 0 ((-1 : ℤ) : WithTop ℤ) := by
  obtain ⟨hcycle, -, c, hc, -, hnf, hfold⟩ :=
    (dbm_shortestPathClosure_normalForm 3).1 chain ⟨_, mem_dbmDomain_chain⟩
  rw [foldl_chain] at hfold
  subst hfold
  exact ⟨hcycle, hnf, hc 0 2, hc 1 0⟩

-- `chainClosure` has zero diagonal and satisfies every triangle inequality, so by the local
-- characterization it is its own closure.
example : (List.finRange 3).foldl (fun b k => dbmClosureStep k b) chainClosure =
    chainClosure := by
  obtain ⟨-, -, c, -, -, hnf, hfold⟩ :=
    (dbm_shortestPathClosure_normalForm 3).1 chainClosure ⟨_, mem_dbmDomain_chainClosure⟩
  rw [hfold, ← hnf.2.1.2 ⟨fun i j k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> decide,
    fun i => by fin_cases i <;> decide⟩]

/-! ### Rational bounds -/

/-- The bounds `x₁ - x₀ ≤ 1/2`, `x₂ - x₁ ≤ 1/3` and `x₂ - x₀ ≤ 1`; every other entry is `⊤`. -/
private def ratChain : Matrix (Fin 3) (Fin 3) (WithTop ℚ) :=
  !![⊤, ((1 / 2 : ℚ) : WithTop ℚ), 1; ⊤, ⊤, ((1 / 3 : ℚ) : WithTop ℚ); ⊤, ⊤, ⊤]

-- Weights add the consecutive entries; an absent entry gives `⊤`, a single index gives `0`.
example : rationalDBMPathWeight ratChain [0, 1, 2] = ((5 / 6 : ℚ) : WithTop ℚ) ∧
    rationalDBMPathWeight ratChain [0, 2] = 1 ∧ rationalDBMPathWeight ratChain [0, 2, 1] = ⊤ ∧
    rationalDBMPathWeight ratChain [2] = 0 := by
  refine ⟨?_, add_zero _, rfl, rfl⟩
  change ((1 / 2 : ℚ) : WithTop ℚ) + (((1 / 3 : ℚ) : WithTop ℚ) + 0) = _
  rw [add_zero, ← WithTop.coe_add]
  norm_num

-- The pivot updates tighten the direct bound `1` on `x₂ - x₀` to the detour `1/2 + 1/3`.
private theorem foldl_ratChain :
    (List.finRange 3).foldl (fun b k => dbmClosureStep k b) ratChain 0 2 =
      ((5 / 6 : ℚ) : WithTop ℚ) := by
  change dbmClosureStep 2 (dbmClosureStep 1 (dbmClosureStep 0 ratChain)) 0 2 = _
  simp only [dbmClosureStep, ratChain]
  norm_num
  rw [← WithTop.coe_add, ← WithTop.coe_one, ← WithTop.coe_min, WithTop.coe_inj,
    min_eq_right (by norm_num)]
  norm_num

-- The theorem's closure of `ratChain` bounds `x₂ - x₀` by `5/6`, the least weight of a chain from
-- `0` to `2`, and an assignment of the domain attains it.
example : IsLeast {a : WithTop ℚ | ∃ p : List (Fin 3),
      p.IsChainFromTo (fun u v => ratChain u v ≠ ⊤) 0 2 ∧ rationalDBMPathWeight ratChain p = a}
      ((5 / 6 : ℚ) : WithTop ℚ) ∧
    ∃ s ∈ dbmDomain ratChain, s 2 - s 0 = 5 / 6 := by
  obtain ⟨-, c, hleast, -, hnf, hfold⟩ := (dbm_shortestPathClosure_normalForm 3).2.1 ratChain
    ⟨0, mem_dbmDomain.2 fun i j => by fin_cases i <;> fin_cases j <;> simp [ratChain]⟩
  have hc : c 0 2 = ((5 / 6 : ℚ) : WithTop ℚ) := hfold ▸ foldl_ratChain
  exact ⟨hc ▸ hleast 0 2 (hc ▸ WithTop.coe_ne_top), hnf.2.2.1 0 2 (5 / 6) hc⟩

/-! ### Real bounds -/

/-- The bounds `x₁ - x₀ ≤ √2` and `x₀ - x₁ ≤ -1`; the diagonal entries are `⊤`. -/
private noncomputable def sqrtPair : Matrix (Fin 2) (Fin 2) (WithTop ℝ) :=
  !![⊤, ((√2 : ℝ) : WithTop ℝ); ((-1 : ℝ) : WithTop ℝ), ⊤]

-- The assignment `(0, √2)` satisfies both bounds, as `1 ≤ √2`.
private theorem mem_dbmDomain_sqrtPair : ![0, √2] ∈ dbmDomain sqrtPair :=
  mem_dbmDomain.2 fun i j => by
    fin_cases i <;> fin_cases j
    · exact le_top
    · change ((√2 - 0 : ℝ) : WithTop ℝ) ≤ ((√2 : ℝ) : WithTop ℝ)
      exact WithTop.coe_le_coe.2 (by simp)
    · change ((0 - √2 : ℝ) : WithTop ℝ) ≤ ((-1 : ℝ) : WithTop ℝ)
      exact WithTop.coe_le_coe.2 (by linarith [Real.one_le_sqrt.2 (by norm_num : (1 : ℝ) ≤ 2)])
    · exact le_top

-- Real weights add the consecutive entries: the cycle `0 → 1 → 0` weighs `√2 - 1`, and the
-- theorem bounds it below by `0`.
example : realDBMPathWeight sqrtPair [0, 1, 0] = ((√2 - 1 : ℝ) : WithTop ℝ) ∧
    0 ≤ realDBMPathWeight sqrtPair [0, 1, 0] := by
  refine ⟨?_, ((dbm_shortestPathClosure_normalForm 2).2.2 sqrtPair
    ⟨_, mem_dbmDomain_sqrtPair⟩).1 0 [0, 1, 0] ?_⟩
  · change ((√2 : ℝ) : WithTop ℝ) + (((-1 : ℝ) : WithTop ℝ) + 0) = _
    rw [add_zero, ← WithTop.coe_add, sub_eq_add_neg]
  · exact List.IsChainFromTo.cons (b := 1) WithTop.coe_ne_top
      (List.IsChainFromTo.cons (b := 0) WithTop.coe_ne_top List.isChainFromTo_singleton)

-- The real closure keeps the irrational bound `√2` on `x₁ - x₀`: by minimality it lies below the
-- matrix itself, and the assignment `(0, √2)`, in the common domain, bounds it from below.
example : ∃ c : Matrix (Fin 2) (Fin 2) (WithTop ℝ),
    IsDBMNormalForm sqrtPair c ∧ c 0 1 = ((√2 : ℝ) : WithTop ℝ) := by
  obtain ⟨-, c, -, -, hnf⟩ :=
    (dbm_shortestPathClosure_normalForm 2).2.2 sqrtPair ⟨_, mem_dbmDomain_sqrtPair⟩
  refine ⟨c, hnf, le_antisymm (hnf.2.2.2.2 sqrtPair rfl 0 1) ?_⟩
  have h := mem_dbmDomain.1 (hnf.2.2.2.1 ▸ mem_dbmDomain_sqrtPair) 0 1
  change ((√2 - 0 : ℝ) : WithTop ℝ) ≤ c 0 1 at h
  rwa [sub_zero] at h

/-! ### No variables -/

-- With no variables the empty assignment satisfies every matrix, which is its own closure.
example (m : Matrix (Fin 0) (Fin 0) (WithTop ℝ)) : IsDBMNormalForm m m := by
  obtain ⟨-, c, -, -, hnf⟩ :=
    (dbm_shortestPathClosure_normalForm 0).2.2 m ⟨Fin.elim0, mem_dbmDomain.2 fun i => i.elim0⟩
  rwa [show c = m from funext fun i => i.elim0] at hnf

end Cslib.StaticAnalysis
