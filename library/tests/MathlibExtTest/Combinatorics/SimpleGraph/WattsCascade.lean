/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import MathlibExt.Combinatorics.SimpleGraph.WattsCascade

/-! # Tests for the Watts fractional-threshold cascade -/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (φ : V → Set.Ioc (0 : ℝ) 1) (seed : Finset V)

example : G.wattsCascade φ seed 0 = seed := by
  rw [wattsCascade.eq_def, Function.iterate_zero_apply]

-- The weighted update agrees with the fractional rule, including equality at the threshold.
private theorem mem_round (v : V) (t : ℕ) :
    v ∈ G.wattsCascade φ seed (t + 1) ↔ v ∈ G.wattsCascade φ seed t ∨
      0 < G.degree v ∧ (φ v : ℝ) ≤
        ((G.neighborFinset v ∩ G.wattsCascade φ seed t).card : ℝ) / G.degree v := by
  rw [wattsCascade.eq_def, Function.iterate_succ_apply', ← wattsCascade.eq_def]
  simp only [ThresholdActivation.step, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and]
  have hcount (A : Finset V) : (∑ u ∈ A, if G.Adj v u then (1 : ℝ) else 0) =
      ((G.neighborFinset v ∩ A).card : ℝ) := by
    have hfilter : A.filter (G.Adj v) = G.neighborFinset v ∩ A := by
      ext u
      simp [and_comm]
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcount]
  by_cases h : G.degree v = 0
  · have hempty : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp h
    simp [h, hempty]
  · have hp := Nat.pos_of_ne_zero h
    rw [ite_eq_right h, and_iff_right hp, le_div_iff₀ (Nat.cast_pos.mpr hp)]

example (v : V) (h : G.degree v = 0) (t : ℕ) : v ∈ G.wattsCascade φ seed t ↔ v ∈ seed := by
  induction t with
  | zero => rw [wattsCascade.eq_def, Function.iterate_zero_apply]
  | succ t ih => simp [mem_round, h, ih]

-- With just one active neighbor the reciprocal degree gives the vulnerability cutoff.
example (v : V) (hv : v ∉ seed) (hk : 0 < G.degree v)
    (h : (G.neighborFinset v ∩ seed).card = 1) :
    v ∈ G.wattsCascade φ seed 1 ↔ G.degree v ≤ ⌊1 / (φ v : ℝ)⌋₊ := by
  have hp := (φ v).property.1
  rw [mem_round G φ seed v 0, wattsCascade.eq_def, Function.iterate_zero_apply,
    or_iff_right hv, and_iff_right hk, h, Nat.cast_one, Nat.le_floor_iff (by positivity),
    le_div_comm₀ hp (Nat.cast_pos.mpr hk)]

example : Monotone (G.wattsCascade φ seed) ∧
    ∃! L, ∀ t ≥ Fintype.card V, G.wattsCascade φ seed t = L := by
  obtain ⟨_, _, _, _, _, hmono, _, hstable, _⟩ := ThresholdActivation.termination
    (fun u v => if G.Adj v u then (1 : ℝ) else 0)
    (fun v => if G.degree v = 0 then 1 else (φ v : ℝ) * G.degree v)
    (by intro u v; split <;> simp) seed
  simp only [funext (wattsCascade.eq_def G φ seed)]
  exact ⟨hmono, _, hstable, fun L hL => (hL _ le_rfl).symm.trans (hstable _ le_rfl)⟩

end SimpleGraph
