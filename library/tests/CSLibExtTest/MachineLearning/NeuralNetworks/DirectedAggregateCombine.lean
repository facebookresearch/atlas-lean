/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.NeuralNetworks.DirectedAggregateCombine
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Tests of directed aggregation, a half-inclusive threshold, and the one-class reduction. -/

namespace Cslib.MachineLearning.AggregateCombineGNN.Tests

open Matrix

private abbrev scalar (c o i r b : ℚ) : GNN Unit 1 where
  L := 1
  one_le_L := by decide
  dim _ := 1
  dim_zero := rfl
  dim_pos _ := by decide
  act _ := ()
  C _ _ _ := c
  Aout _ _ _ := o
  Ain _ _ _ := i
  R _ _ _ := r
  b _ _ := b

-- Only the true vertex is colored. It has an arc to itself and one to false.
private def fork : NGraph 1 Bool where
  Adj u _ := u = true
  color _ := {true}

private noncomputable abbrev sem := aggregateCombineSemantics Unit (fun _ q => q)

open Classical in
private theorem first_layer (S : Semantics Unit (fun _ q => q)) {V : Type} [Fintype V] (G : NGraph 1 V)
    (c o i r b : ℚ) (v : V) :
    S.features (scalar c o i r b) G 1 v 0 =
      c * (if v ∈ G.color 0 then 1 else 0) +
      o * (∑ u : V with G.Adj v u, if u ∈ G.color 0 then 1 else 0) +
      i * (∑ u : V with G.Adj u v, if u ∈ G.color 0 then 1 else 0) +
      r * (∑ u : V, if u ∈ G.color 0 then 1 else 0) + b := by
  classical
  have next := S.features_succ (scalar c o i r b) G 0 v 0
  have init (u : V) : S.features (scalar c o i r b) G 0 u 0 =
      if u ∈ G.color 0 then 1 else 0 := S.features_zero _ _ u 0
  change S.features (scalar c o i r b) G (0 : Fin 1).succ v 0 = _
  rw [next]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.add_apply, Finset.sum_apply]
  change c * S.features (scalar c o i r b) G 0 v 0 +
    o * (∑ u : V with G.Adj v u, S.features (scalar c o i r b) G 0 u 0) +
    i * (∑ u : V with G.Adj u v, S.features (scalar c o i r b) G 0 u 0) +
    r * (∑ u : V, S.features (scalar c o i r b) G 0 u 0) + b = _
  simp only [init]

example : sem.features (scalar 2 3 5 7 11) fork 1 true 0 = 28 ∧
    sem.features (scalar 2 3 5 7 11) fork 1 false 0 = 23 := by
  constructor <;> rw [first_layer] <;> simp only [Finset.sum_filter, Fintype.sum_bool] <;>
    norm_num [fork]

-- A readout-only network outputs one half from the single colored vertex, so it accepts
-- even the uncolored isolated-from-outgoing-edges vertex at the exact threshold.
example : sem.accepts (scalar 0 0 0 (1/2) 0) fork false ∧
    ¬ sem.accepts (scalar 0 0 0 (1/3) 0) fork false := by
  constructor
  · rw [sem.accepts_iff]
    change (1/2 : ℚ) ≤ sem.features (scalar 0 0 0 (1/2) 0) fork 1 false 0
    rw [first_layer]; norm_num [fork, Fintype.sum_bool]
  · rw [sem.accepts_iff]
    change ¬ (1/2 : ℚ) ≤ sem.features (scalar 0 0 0 (1/3) 0) fork 1 false 0
    rw [first_layer]; norm_num [fork, Fintype.sum_bool]

-- Global aggregation counts vertices, not distinct feature vectors. One colored vertex
-- contributes 1/3 (rejected); a second identical, disconnected vertex gives 2/3 (accepted).
private def isolated (V : Type) : NGraph 1 V where
  Adj _ _ := False
  color _ := Set.univ

example : ¬ sem.accepts (scalar 0 0 0 (1/3) 0) (isolated Unit) () ∧
    sem.universallySatisfiable (scalar 0 0 0 (1/3) 0) := by
  constructor
  · rw [sem.accepts_iff]
    change ¬ (1/2 : ℚ) ≤ sem.features (scalar 0 0 0 (1/3) 0) (isolated Unit) 1 () 0
    rw [first_layer]; norm_num [isolated]
  · apply (sem.universallySatisfiable_iff _).mpr
    refine ⟨Bool, inferInstance, inferInstance, isolated Bool, fun v => ?_⟩
    rw [sem.accepts_iff]
    change (1/2 : ℚ) ≤ sem.features (scalar 0 0 0 (1/3) 0) (isolated Bool) 1 v 0
    rw [first_layer]; norm_num [isolated, Fintype.sum_bool]

private def loops : NGraph 1 Bool where
  Adj := (· = ·)
  color _ := Set.univ

private def swapGraph : NGraph 1 Bool where
  Adj := (· ≠ ·)
  color _ := Set.univ

-- Two loops and one directed two-cycle are not isomorphic (only the first has loops).
-- Nevertheless all their vertices have indegree and outdegree one and identical colors.
-- Test the all-layer conclusion for an arbitrary network, including its global readout.
example {α : Type*} (σ : α → ℚ → ℚ) (N : GNN α 1) (v w : Bool) :
    let S := aggregateCombineSemantics α σ
    (∀ k, S.features N loops k v = S.features N swapGraph k w) ∧
      (S.accepts N loops v ↔ S.accepts N swapGraph w) := by
  classical
  apply regular_features_and_acceptance _ N loops swapGraph rfl Set.univ 1 1
  · simp [loops]
  · simp [swapGraph]
  all_goals intro u; cases u <;> simp [loops, swapGraph, Finset.filter_insert, Finset.filter_singleton]

end Cslib.MachineLearning.AggregateCombineGNN.Tests
