/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MetricDimensionMetricDimensionMemNP
import Mathlib.Tactic.FinCases

/-!
# METRIC DIMENSION NP membership tests

The tests decide the path on three vertices with bound `1`, which an end vertex resolves, an
edgeless instance on two vertices, which is disconnected, a malformed instance with bound `0`, a
malformed instance with a repeated edge and an undecodable bit string, and they extract the
verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.MetricDimensionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MetricDimension

/-- The path `0 - 1 - 2` with bound `1`. -/
private abbrev path3 : MetricDimensionInstance := (3, [(0, 1), (1, 2)], 1)

private theorem adj01 : (Graph path3).Adj 0 1 := by
  simp [Graph, path3, Cslib.Complexity.Karp.edgeGraph]

private theorem adj12 : (Graph path3).Adj 1 2 := by
  simp [Graph, path3, Cslib.Complexity.Karp.edgeGraph]

private theorem not_adj02 : ¬ (Graph path3).Adj 0 2 := by
  simp [Graph, path3, Cslib.Complexity.Karp.edgeGraph]

private theorem connected_path3 : (Graph path3).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact adj01.reachable
  · exact adj01.reachable.trans adj12.reachable

private theorem dist02 : (Graph path3).dist 0 2 = 2 := by
  have hle := SimpleGraph.dist_le
    (SimpleGraph.Walk.cons adj01 (SimpleGraph.Walk.cons adj12 SimpleGraph.Walk.nil))
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
  have h0 : (Graph path3).dist 0 2 ≠ 0 := by
    rw [Ne, (connected_path3.preconnected 0 2).dist_eq_zero_iff]
    decide
  have h1 : (Graph path3).dist 0 2 ≠ 1 := by
    rw [Ne, SimpleGraph.dist_eq_one_iff_adj]
    exact not_adj02
  omega

private theorem dist_from0 (v : Fin 3) : (Graph path3).dist 0 v = v := by
  fin_cases v
  · exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr adj01
  · exact dist02

private theorem path3_accepted : metricDimensionDec (bitEncode path3) = true := by
  simp only [metricDimensionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold path3; decide, connected_path3, by decide, by decide⟩, {0}, by decide,
    fun u v huv => ⟨0, Finset.mem_singleton_self _, ?_⟩⟩
  rw [SimpleGraph.dist_comm, dist_from0, dist_from0]
  exact fun h => huv (Fin.ext h)

/-- Two vertices and no edge, with bound `1`: the graph is disconnected. -/
private abbrev edgeless : MetricDimensionInstance := (2, [], 1)

private theorem edgeless_rejected : metricDimensionDec (bitEncode edgeless) = false := by
  simp only [metricDimensionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, hc, -⟩, -⟩
  have hbot : Graph edgeless = ⊥ := by
    ext a b
    simp [Graph, edgeless, Cslib.Complexity.Karp.edgeGraph]
  have h := hc.preconnected (0 : Fin 2) 1
  rw [hbot, SimpleGraph.reachable_bot] at h
  exact absurd h (by decide)

-- The bound `0` is not positive, so the instance is malformed.
example : metricDimensionDec (bitEncode ((2, [(0, 1)], 0) : MetricDimensionInstance)) = false := by
  simp [metricDimensionDec, WellFormed]

/-- A repeated edge makes the instance malformed. -/
private abbrev repeated : MetricDimensionInstance := (2, [(0, 1), (0, 1)], 1)

private theorem repeated_rejected : metricDimensionDec (bitEncode repeated) = false := by
  simp [metricDimensionDec, repeated, WellFormed]

example : metricDimensionDec [true] = false := by
  have hd : bitDecode (α := MetricDimensionInstance) [true] = none := rfl
  simp [metricDimensionDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode path3).length ∧
      R (bitEncode path3, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode edgeless).length →
      R (bitEncode edgeless, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode repeated).length →
      R (bitEncode repeated, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := metricDimension_mem_NP
  refine ⟨p, R, hR, (h _).mp path3_accepted, fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode edgeless, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [edgeless_rejected] at ha
      contradiction
  · cases hr : R (bitEncode repeated, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [repeated_rejected] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.MetricDimensionMemNP
