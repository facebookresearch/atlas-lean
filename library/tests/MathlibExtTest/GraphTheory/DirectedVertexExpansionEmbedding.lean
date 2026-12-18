/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.DirectedVertexExpansionEmbedding
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Finset MathlibExt.Combinatorics.Graph.ArcNetwork
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (cutCapacity)
open MathlibExt.Combinatorics.HamidouneReverseConnectivityAIMCombinatoricsProblem191Wanted
  (IsDirectedPath)

private abbrev V := Fin 3
private def next (i : V) : V := i + 1
private def arc (x y : V) : ℕ := if next x = y then 1 else 0
private abbrev w (x y : V) : ℝ := (arc x y : ℝ)

-- The witness is a directed 3-cycle. All its nontrivial cuts have capacity at least one.
private theorem degree_two (u : V) : (∑ v, (w u v + w v u)) = 2 := by
  exact_mod_cast (show (∑ v, (arc u v + arc v u)) = 2 from (by decide : ∀ i : V,
    (∑ v, (arc i v + arc v i)) = 2) u)

private theorem cut_lower (U : Finset V) (hu : U.Nonempty) (huc : Uᶜ.Nonempty) :
    (1 / 2 : ℝ) * min (∑ u ∈ U, ∑ v, (w u v + w v u)) (∑ u ∈ Uᶜ, ∑ v, (w u v + w v u)) ≤
      cutCapacity w U := by
  have H : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      min A.card Aᶜ.card ≤ ∑ x ∈ A, ∑ y ∈ univ \ A, arc x y := by decide
  have H' : min (U.card : ℝ) Uᶜ.card ≤ cutCapacity w U := by
    unfold cutCapacity w
    exact_mod_cast H U hu huc
  simp_rw [degree_two]
  simp only [sum_const, nsmul_eq_mul]
  by_cases h : (U.card : ℝ) ≤ Uᶜ.card
  · rw [min_eq_left h] at H'
    rw [min_eq_left (mul_le_mul_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2))]
    linarith only [H']
  · have h' := le_of_not_ge h
    rw [min_eq_right h'] at H'
    rw [min_eq_right (mul_le_mul_of_nonneg_right h' (by norm_num : (0 : ℝ) ≤ 2))]
    linarith only [H']

private def host : Digraph V := ⟨fun x y ↦ x ≠ y ∧ (x ≠ 2 ∨ y ≠ 0)⟩
private instance : DecidableRel host.Adj := fun x y ↦
  inferInstanceAs (Decidable (x ≠ y ∧ (x ≠ 2 ∨ y ≠ 0)))
private def route (i : V) : List V := if i = 2 then [2, 1, 0] else [i, next i]

-- The host has a direct 0→2 edge but no 2→0 edge. The missing witness edge is routed via 1.
example : let L : Finset V := {0}; let R : Finset V := {2}
    (1 / 2 : ℝ) / 3 * min (L.card : ℝ) R.card ≤ ((L ∪ R)ᶜ.card : ℝ) := by
  intro L R
  apply host.vertex_expansion_of_path_embedding w (by norm_num) (by norm_num)
    (fun u ↦ by rw [degree_two]; norm_num) cut_lower id next route (fun _ ↦ 1) (by simp)
  · intro i
    unfold IsDirectedPath
    fin_cases i <;> decide
  · funext x y
    fin_cases x <;> fin_cases y <;> norm_num [aggregate, w, arc, next] <;> decide
  · intro v
    simp only [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (card_filter_le univ (fun i ↦ v ∈ route i))
  · exact ⟨0, by simp [L]⟩
  · exact ⟨2, by simp [R]⟩
  · decide
  · right; decide
