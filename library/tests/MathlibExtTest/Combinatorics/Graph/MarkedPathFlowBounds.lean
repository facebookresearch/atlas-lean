/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Graph.MarkedPathFlowBounds

/-!
# Tests for the range of marked path weight

Both endpoints of the interval are attained, and the upper endpoint is at most the source
outflow. On two parallel arcs carrying `1` (marked) and `2` (unmarked), the source outflow is
`3`, the maximum avoiding flow `2` and the maximum first-hit flow `1`, so every decomposition
gives the marked paths weight exactly `1`.
-/

open MathlibExt.Combinatorics.Graph.ArcNetwork

namespace MarkedPathFlowBoundsTest

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Both endpoints are attained by some decomposition. -/
example (tail head : E → V) (s t : V) (hst : s ≠ t) (hs : ∀ e, head e ≠ s)
    (ht : ∀ e, tail e ≠ t) (rank : V → ℕ) (hr : ∀ e, rank (tail e) < rank (head e))
    (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hbal : ∀ v, v ≠ s → v ≠ t → (incidenceMatrix tail head).mulVec x v = 0) (M : Finset E) :
    maximumFirstHitFlow tail head x s M ∈ attainableMarkedWeights tail head s t x M ∧
      -((incidenceMatrix tail head).mulVec x s) - maximumAvoidingFlow tail head x s t M ∈
        attainableMarkedWeights tail head s t x M := by
  obtain ⟨hle, heq⟩ := attainableMarkedWeights_bounds tail head s t hst hs ht rank hr x hx hbal M
  rw [heq]
  exact ⟨⟨hle, le_rfl⟩, ⟨le_rfl, hle⟩⟩

/-- The maximum first-hit flow never exceeds the source outflow. -/
example (tail head : E → V) (s t : V) (hst : s ≠ t) (hs : ∀ e, head e ≠ s)
    (ht : ∀ e, tail e ≠ t) (rank : V → ℕ) (hr : ∀ e, rank (tail e) < rank (head e))
    (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hbal : ∀ v, v ≠ s → v ≠ t → (incidenceMatrix tail head).mulVec x v = 0) (M : Finset E) :
    maximumFirstHitFlow tail head x s M ≤ -((incidenceMatrix tail head).mulVec x s) := by
  obtain ⟨hle, heq⟩ := attainableMarkedWeights_bounds tail head s t hst hs ht rank hr x hx hbal M
  have hmem : maximumFirstHitFlow tail head x s M ∈ attainableMarkedWeights tail head s t x M := by
    rw [heq]
    exact ⟨hle, le_rfl⟩
  exact le_outflow_of_mem_attainableMarkedWeights hmem hst

-- Two parallel arcs from `false` to `true`: arc `false` is marked and carries `1`, arc `true`
-- is unmarked and carries `2`.
private def pTail (_ : Bool) : Bool := false
private def pHead (_ : Bool) : Bool := true
private def pLoad (e : Bool) : ℝ := if e then 2 else 1
private def pMarked : Finset Bool := {false}

private theorem pLoad_nonneg (e : Bool) : 0 ≤ pLoad e := by
  cases e <;> norm_num [pLoad]

private theorem p_outflow : -((incidenceMatrix pTail pHead).mulVec pLoad false) = 3 := by
  simp [incidence_mulVec, pTail, pHead, pLoad, Finset.filter_true_of_mem]
  norm_num

-- Only the unmarked arc survives the deletion, so the avoiding flow is its load.
private theorem p_avoiding : maximumAvoidingFlow pTail pHead pLoad false true pMarked = 2 := by
  have hg := isGreatest_maximumArcFlowValue (fun e : {e : Bool // e ∉ pMarked} => pTail e.1)
    (fun e => pHead e.1) (fun e => pLoad e.1) (fun e => pLoad_nonneg e.1) false true
    Bool.false_ne_true
  have hsum : ∀ f : Bool → ℝ, ∑ e : {e : Bool // e ∉ pMarked}, f e.1 = f true := by
    intro f
    rw [← Finset.sum_subtype {true} (by decide) f, Finset.sum_singleton]
  apply hg.unique
  constructor
  · refine ⟨fun _ => 2, ⟨fun _ => by norm_num, fun e => ?_, fun v h1 h2 => ?_⟩, ?_⟩
    · obtain ⟨e, he⟩ := e
      cases e
      · simp [pMarked] at he
      · simp [pLoad]
    · cases v <;> simp_all
    · simp only [incidence_mulVec, pTail, pHead]
      simp [Finset.filter_true_of_mem, hsum (fun _ => (2 : ℝ))]
  · rintro _ ⟨g, ⟨-, hc, -⟩, rfl⟩
    simp only [incidence_mulVec, pTail, pHead]
    simp only [Bool.true_eq_false, Finset.filter_false, Finset.sum_empty, Finset.filter_true,
      zero_sub, neg_neg]
    calc ∑ e, g e ≤ ∑ e : {e : Bool // e ∉ pMarked}, pLoad e.1 :=
          Finset.sum_le_sum fun e _ => hc e
      _ = 2 := by rw [hsum]; simp [pLoad]

-- Redirecting the marked arc to a fresh sink, conservation at `some true` stops the
-- unmarked arc, so the first-hit flow is the load of the marked arc.
private theorem p_firstHit : maximumFirstHitFlow pTail pHead pLoad false pMarked = 1 := by
  have hg := isGreatest_maximumArcFlowValue (fun e => some (pTail e))
    (redirectedHead pMarked pHead) pLoad pLoad_nonneg (some false) none (by simp)
  apply hg.unique
  constructor
  · refine ⟨fun e => if e then 0 else 1, ⟨fun e => ?_, fun e => ?_, fun u h1 h2 => ?_⟩, ?_⟩
    · cases e <;> norm_num
    · cases e <;> norm_num [pLoad]
    · rcases u with _ | _ | _
      · exact absurd rfl h2
      · exact absurd rfl h1
      · simp [incidence_mulVec, pTail, pHead, redirectedHead, pMarked, Finset.sum_filter]
    · simp [incidence_mulVec, pTail, pHead, redirectedHead, pMarked]
  · rintro _ ⟨g, ⟨-, hc, hb⟩, rfl⟩
    have h1 := hb (some true) (by simp) (by simp)
    simp [incidence_mulVec, pTail, pHead, redirectedHead, pMarked, Finset.sum_filter] at h1 ⊢
    have h2 := hc false
    simp [pLoad] at h2
    linarith

/-- On two parallel arcs carrying `1` (marked) and `2` (unmarked), both endpoint formulas
give `1`: the source outflow `3` minus the avoiding flow `2`, and the first-hit flow `1`. So
every decomposition gives the marked paths weight exactly `1`. -/
example : attainableMarkedWeights pTail pHead false true pLoad pMarked = {1} := by
  obtain ⟨-, heq⟩ := attainableMarkedWeights_bounds pTail pHead false true Bool.false_ne_true
    (fun _ => by simp [pHead]) (fun _ => by simp [pTail]) (fun v => if v then 1 else 0)
    (fun _ => by simp [pTail, pHead]) pLoad pLoad_nonneg
    (fun v h1 h2 => by cases v <;> simp_all) pMarked
  rw [heq, p_outflow, p_avoiding, p_firstHit]
  norm_num

end MarkedPathFlowBoundsTest
