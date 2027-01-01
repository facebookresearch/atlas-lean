/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.OuterEnergyWalk
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Scores of the outer single-vertex switches

The interpolation centre does not depend on the deleted set. Changing one vertex gives a
bounded unperturbed score step and a centered sample of weights in `[-1,1]` as its error.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Score of a background before the deletion is revealed, excluding the terms common to
all indices. `a` is its reference petal degree and `z` the number of added petals. -/
@[expose] public noncomputable def outerScore {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W U : Finset (Fin n)) (α : ℝ) (z : ℕ) (a : ℝ) : ℝ :=
  edgesIn G W + α * entries G.Adj W U + z * a

private theorem entries_insert {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C U : Finset (Fin n)) (v : Fin n) (hv : v ∉ C) :
    entries G.Adj (insert v C) U = entries G.Adj {v} U + entries G.Adj C U := by
  rw [← singleton_union,entries_union_left G.Adj (disjoint_singleton_left.mpr hv)]

private theorem edgesIn_insert {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) (v : Fin n) (hv : v ∉ C) :
    edgesIn G (insert v C) = edgesIn G C + entries G.Adj {v} C := by
  have h := twice_edgesIn G {v}
  have h0 : entries G.Adj {v} {v} = 0 := by simp [entries_eq_sum]
  rw [h0] at h
  rw [← singleton_union,edgesIn_union G _ C (disjoint_singleton_left.mpr hv)]
  omega

/-- Replacing one vertex can increase the score by at most `2n+zk` when `0 ≤ α ≤ 1`
and the reference degree changes by at most `k`. -/
public theorem outer_score_step_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C U : Finset (Fin n)) (u v : Fin n) (hu : u ∉ C) (hv : v ∉ C) {α a b : ℝ} (hα : 0 ≤ α)
    (hα' : α ≤ 1) {k z : ℕ} (hab : |b - a| ≤ k) :
    outerScore G (insert v C) U α z b - outerScore G (insert u C) U α z a ≤
      2 * n + z * (k : ℝ) := by
  have hcap (p : Fin n) (T : Finset (Fin n)) : (entries G.Adj {p} T : ℝ) ≤ n := by
    have hh := Rel.card_interedges_le_mul G.Adj {p} T
    rw [card_singleton,one_mul] at hh
    exact_mod_cast hh.trans (by simpa only [Fintype.card_fin] using card_le_univ T)
  have h₁ := mul_le_mul (hcap v U) hα' hα (Nat.cast_nonneg _)
  have h₂ := mul_nonneg hα (Nat.cast_nonneg (α := ℝ) (entries G.Adj {u} U))
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hab).2 (Nat.cast_nonneg (α := ℝ) z)
  simp only [outerScore,edgesIn_insert G _ _ hv, edgesIn_insert G _ _ hu,entries_insert G _ _ _ hv,
    entries_insert G _ _ _ hu,Nat.cast_add]
  linarith only [h₁,h₂,h₃,hcap v C,Nat.cast_nonneg (α := ℝ) (entries G.Adj {u} C)]

/-- In a single replacement, the actual score change, less the population score change,
is the negative of the centered deletion-sample sum for the difference of the two adjacency
indicators. -/
public theorem outer_score_error {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C U D : Finset (Fin n)) (u v : Fin n) (hu : u ∉ C) (hv : v ∉ C) (hD : D ⊆ U)
    (m z : ℕ) (a b : ℝ) :
    let α := 1 - (m : ℝ) / U.card
    let w t := (petalWeight G {v} {u} t : ℝ)
    outerScore G (insert v C) (U \ D) 1 z b - outerScore G (insert u C) (U \ D) 1 z a =
      (outerScore G (insert v C) U α z b - outerScore G (insert u C) U α z a) -
        ((∑ t ∈ D, w t) - (m : ℝ) / U.card * ∑ t ∈ U, w t) := by
  intro α w
  have he (p : Fin n) : (entries G.Adj {p} (U \ D) : ℝ) + entries G.Adj {p} D =
      entries G.Adj {p} U := by
    have sym ⦃a b⦄ : G.Adj a b → G.Adj b a := G.adj_symm
    rw [entries_swap G.Adj sym {p} (U \ D),entries_swap G.Adj sym {p} D,
      entries_swap G.Adj sym {p} U]
    have h := entries_union_left G.Adj disjoint_sdiff_self_left {p} (A := U \ D) (B := D)
    rw [sdiff_union_of_subset hD] at h
    exact_mod_cast h.symm
  simp only [outerScore,entries_insert G _ _ _ hv,entries_insert G _ _ _ hu,Nat.cast_add,α,w,
    ← Int.cast_sum,sum_petalWeight,Int.cast_sub,Int.cast_natCast]
  linarith only [he v,he u]

end MathlibExt.GraphTheory.RamseyInducedSizes
