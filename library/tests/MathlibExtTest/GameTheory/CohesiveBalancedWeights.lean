/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AdditiveGames
import MathlibExt.GameTheory.CohesiveBalancedWeights
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.ApproximateCore

section Abstract

variable {P : Type*} [Fintype P] [DecidableEq P]

-- Cohesive to integral families: the weights of any partition satisfy the balancedness
-- inequality.
example (v : CoopGame P) (hv : IsCohesive v) (Q : Finpartition (univ : Finset P)) :
    ∑ S : Finset P, (if S ∈ Q.parts then (1 : ℝ) else 0) * v.charFun (S : Set P) ≤
      v.charFun Set.univ :=
  (isCohesive_iff_forall_isIntegralBalancedWeights v).mp hv _
    (isIntegralBalancedWeights_iff_exists_finpartition.mpr ⟨Q, fun _ => rfl⟩)

-- Integral families to cohesive: the inequality for every integral family gives cohesion, and
-- with it the singleton bound `∑ᵢ v({i}) ≤ v(N)`.
example (v : CoopGame P) (h : ∀ w : Finset P → ℝ, IsIntegralBalancedWeights w →
      ∑ S : Finset P, w S * v.charFun (S : Set P) ≤ v.charFun Set.univ) :
    ∑ i, v.charFun {i} ≤ v.charFun Set.univ :=
  ((isCohesive_iff_forall_isIntegralBalancedWeights v).mpr h).sum_charFun_singleton_le

-- Every balanced game is cohesive: integral balanced weights are balanced weights.
example (v : CoopGame P) (hv : IsBalanced v) : IsCohesive v :=
  (isCohesive_iff_forall_isIntegralBalancedWeights v).mpr fun w hw =>
    (isBalanced_iff_forall_isBalancedWeights v).mp hv w hw.toIsBalancedWeights

-- An additive game meets the inequality for every integral family.
example (v : CoopGame P) (hv : IsAdditive v) (w : Finset P → ℝ)
    (hw : IsIntegralBalancedWeights w) :
    ∑ S : Finset P, w S * v.charFun (S : Set P) ≤ v.charFun Set.univ :=
  (isCohesive_iff_forall_isIntegralBalancedWeights v).mp hv.isCohesive w hw

end Abstract

-- Two players worth `1` each alone but `1` together: some integral family violates the
-- inequality.
open Classical in
private noncomputable def overpromised : CoopGame (Fin 2) where
  charFun S := if S = ∅ then 0 else 1
  empty := by simp

example : ∃ w : Finset (Fin 2) → ℝ, IsIntegralBalancedWeights w ∧
    overpromised.charFun Set.univ < ∑ S : Finset (Fin 2), w S * overpromised.charFun ↑S := by
  have hnot : ¬ IsCohesive overpromised := fun h => by
    have := h.sum_charFun_singleton_le
    simp [overpromised, Set.singleton_ne_empty, Set.univ_nonempty.ne_empty] at this
  rw [isCohesive_iff_forall_isIntegralBalancedWeights] at hnot
  push Not at hnot
  exact hnot
