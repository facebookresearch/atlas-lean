/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.WeightedNetworkCongestion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for weighted network congestion games

`twoLinks`: two parallel arcs from vertex `0` to vertex `1`, both with delay `x`, and two players
of weights `1` and `2`, modelled as in `exists_not_isPureNash`. The players' paths are exactly the
two one-arc paths. The profile in which the players use different arcs is a pure Nash equilibrium,
and the profile in which both use arc `0` is not: the heavier player gains by moving to arc `1`.
The theorem itself is checked to give a game with a strategy profile and no pure Nash equilibrium.
-/

namespace MathlibExtTest.GameTheory.WeightedNetworkCongestion

open Finset
open scoped NNReal
open MathlibExt.Combinatorics.Graph.ArcNetwork (IsArcWalk walk_cons_pair)
open MathlibExt.GameTheory.PotentialGame (CongestionGame IsPureNash)
open MathlibExt.GameTheory.WeightedNetworkCongestion

-- Two parallel arcs from vertex `0` to vertex `1`.
def tail2 : Fin 2 → Fin 2 := fun _ => 0
def head2 : Fin 2 → Fin 2 := fun _ => 1

abbrev Path2 := {l : List (Fin 2) // IsArcWalk tail2 head2 0 1 l ∧ (0 :: l.map head2).Nodup}

def arc0 : Path2 := ⟨[0], by simp [IsArcWalk, tail2, head2], by decide⟩
def arc1 : Path2 := ⟨[1], by simp [IsArcWalk, tail2, head2], by decide⟩

@[simp] theorem arc0_val : arc0.val = [0] := rfl
@[simp] theorem arc1_val : arc1.val = [1] := rfl

-- Every path is one of the two arcs.
theorem path2_cases (p : Path2) : p = arc0 ∨ p = arc1 := by
  obtain ⟨l, hw, hn⟩ := p
  rcases l with _ | ⟨a, l⟩
  · exact absurd (hw.1 rfl) (by decide)
  · obtain ⟨-, hw'⟩ := walk_cons_pair hw
    rcases l with _ | ⟨b, l⟩
    · fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    · obtain ⟨hb, -⟩ := walk_cons_pair hw'
      simp [tail2, head2] at hb

def twoLinks : CongestionGame (Fin 2) (Fin 2) fun _ => Path2 where
  uses _ p := p.val.toFinset
  delay _ _ := 0

@[simp] def wt2 : Fin 2 → ℝ≥0
  | 0 => 1 | 1 => 2

@[simp] noncomputable def lat2 (_ : Fin 2) (x : ℝ≥0) : ℝ := x

theorem cost_eq (q : Fin 2 → Path2) (i : Fin 2) :
    twoLinks.weightedCost wt2 lat2 i q =
      (wt2 i : ℝ) * ∑ e ∈ (q i).val.toFinset,
        lat2 e (∑ j, if e ∈ (q j).val.toFinset then wt2 j else 0) := by
  simp only [CongestionGame.weightedCost, CongestionGame.weightedLoad_eq_sum_ite]
  rfl

-- Different arcs: player `0` pays `1` and would pay `3` on arc `1`; player `1` pays `4` and
-- would pay `6` on arc `0`.
theorem isPureNash_split :
    IsPureNash (twoLinks.weightedCost wt2 lat2) fun i => if i = 0 then arc0 else arc1 := by
  intro i p
  rw [cost_eq, cost_eq]
  fin_cases i <;> rcases path2_cases p with rfl | rfl <;>
    simp [Function.update_apply, Fin.sum_univ_two]

-- Both on arc `0`: player `1` pays `6` there and `4` on arc `1`.
theorem not_isPureNash_both : ¬ IsPureNash (twoLinks.weightedCost wt2 lat2) fun _ => arc0 := by
  intro h
  have hd := h 1 arc1
  rw [cost_eq, cost_eq] at hd
  simp [Function.update_apply, Fin.sum_univ_two] at hd
  norm_num at hd

-- The theorem's game has a strategy profile, and none is a pure Nash equilibrium.
example : ∃ (V E : Type) (_ : DecidableEq E) (tail head : E → V) (src snk : V)
    (w : Fin 2 → ℝ≥0) (lat : E → ℝ≥0 → ℝ),
    ∃ s : Fin 2 → {l : List E // IsArcWalk tail head src snk l ∧ (src :: l.map head).Nodup},
      ¬ IsPureNash
        (CongestionGame.weightedCost
          (⟨fun _ p => p.val.toFinset, fun _ _ => 0⟩ : CongestionGame (Fin 2) E fun _ =>
            {l : List E // IsArcWalk tail head src snk l ∧ (src :: l.map head).Nodup})
          w lat) s := by
  obtain ⟨V, E, _, _, _, tail, head, src, snk, w, a, b, c, -, -, ⟨p⟩, h⟩ := exists_not_isPureNash
  exact ⟨V, E, _, tail, head, src, snk, w, _, fun _ => p, h _⟩

end MathlibExtTest.GameTheory.WeightedNetworkCongestion
