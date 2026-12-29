/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Hyperspace.Wijsman
import Mathlib.Tactic

open Set Filter Metric TopologicalSpace Topology
open scoped ENNReal NNReal

namespace WijsmanTest

local notation "Fell(" X ")" => TopologicalSpace.generateFrom
  (Set.union (Set.ofPred (fun S ↦ ∃ K : Set X, IsCompact K ∧
    S = Set.ofPred (fun F : Closeds X ↦ Disjoint (F : Set X) K)))
   (Set.ofPred (fun S ↦ ∃ U : Set X, IsOpen U ∧
    S = Set.ofPred (fun F : Closeds X ↦ Set.Nonempty (Set.inter (F : Set X) U)))))

-- On a proper metric space the empty set gives no exception.
example : Fell(ℝ) = Wijsman.topology ℝ := Wijsman.proper_iff.1.mpr inferInstance

-- For any metric space, even one with no compact balls of positive radius, the neighborhoods
-- agree at the full set: the distances all vanish there.
example {X : Type*} [MetricSpace X] :
    @nhds _ Fell(X) (⊤ : Closeds X) = @nhds _ (Wijsman.topology X) ⊤ := by
  apply (Wijsman.local_test ⊤).1.mpr; intro x r hr
  exact False.elim (not_lt_of_ge bot_le (infEDist_zero_of_mem (mem_univ x) ▸ hr))

private structure Index where
  val : ℕ
  deriving DecidableEq

private instance : Infinite Index :=
  Infinite.of_injective Index.mk (fun _ _ he ↦ congrArg Index.val he)

private instance : MetricSpace Index where
  dist m n := if m = n then 0 else 1
  dist_self := by simp
  dist_comm m n := by simp [eq_comm]
  dist_triangle m n k := by split_ifs <;> simp_all
  eq_of_dist_eq_zero := by intro x y e; split_ifs at e <;> simp_all

-- This is an actual infinite equidistant metric, not the usual unbounded metric on ℕ.
example :
    (∀ F : Closeds Index, @nhds _ Fell(Index) F = @nhds _ (Wijsman.topology Index) F ↔
      (F : Set Index).Nonempty) ∧
    ∃ u : ℕ → Index, Tendsto (fun n ↦ ({u n} : Closeds Index)) atTop (@nhds _ Fell(Index) ⊥) ∧
      ¬ Tendsto (fun n ↦ ({u n} : Closeds Index)) atTop (@nhds _ (Wijsman.topology Index) ⊥) := by
  apply Wijsman.equidistant; intro x y hne; change (if x = y then 0 else 1 : ℝ) = 1; simp [hne]

-- The half-open interval has a failure at a nonempty set, so even the induced topologies differ.
example : ∃ b : Set.Ioc (0 : ℝ) 1,
    @nhds _ Fell(Set.Ioc (0 : ℝ) 1) ({b} : Closeds _) ≠
      @nhds _ (Wijsman.topology _) {b} := by
  obtain ⟨u,b,x,_,_,_,hF,hW⟩ := Wijsman.half_open_interval
  refine ⟨b,fun eq ↦ hW ?_⟩
  rw [eq,Wijsman.topology,nhds_induced,tendsto_comap_iff,tendsto_pi_nhds] at hF
  simpa only [Function.comp_apply,Closeds.coe_singleton,infEDist_singleton] using hF x

end WijsmanTest
