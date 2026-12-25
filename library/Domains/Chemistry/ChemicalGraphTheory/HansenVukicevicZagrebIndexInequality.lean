/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hansen–Vukičević Zagreb index inequality for chemical graphs

For every chemical graph, a graph of maximum degree at most $4$, the first Zagreb index per
vertex is at most the second Zagreb index per edge, $M_1/n \le M_2/m$. Equality holds for
regular graphs and for semiregular bipartite graphs, and the inequality fails for some graphs
with a vertex of larger degree.

## Main results

* `zagrebFirstIndex_div_le_zagrebSecondIndex_div_of_degree_le_four`: $M_1(G)/n \le M_2(G)/m$ when
  every vertex of $G$ has degree at most $4$ ($n \ge 1$, $m \ge 1$).
* `zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree`: equality for $d$-regular
  graphs (without requiring $d \le 4$).
* `zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite`: equality for
  semiregular bipartite graphs (without requiring $a, b \le 4$).
* `zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph`: $K_{1,5} \cup K_3$
  violates the inequality, with $M_1 = 42$, $M_2 = 37$, $m = 8$, $n = 9$ and $\deg(0) = 5$.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

section Helpers

/-- Split a sum over ordered adjacent pairs into pairs `(u, v)` with `u < v`. -/
private lemma sum_adj_eq_sum_lt_add {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (g : Fin n → Fin n → ℝ) :
    (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then g u v else 0) =
      ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then g u v + g v u else 0 := by
  have hpoint : ∀ u v : Fin n,
      (if G.Adj u v then g u v else 0) =
        (if u < v ∧ G.Adj u v then g u v else 0) +
          (if v < u ∧ G.Adj u v then g u v else 0) := by
    intro u v
    by_cases hadj : G.Adj u v
    · rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with huv | huv
      · simp [hadj, huv, not_lt.mpr huv.le]
      · simp [hadj, huv, not_lt.mpr huv.le]
    · simp [hadj]
  have hrhs :
      (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then g u v + g v u else 0) =
        (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then g u v else 0) +
          ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then g v u else 0 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hpoint, Finset.sum_add_distrib, hrhs]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [G.adj_comm]

private lemma sum_adj_const_one {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u : Fin n) :
    (∑ v : Fin n, if G.Adj u v then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
  have hmem : ∀ v : Fin n, G.Adj u v ↔ v ∈ G.neighborFinset u := fun v ↦
    (G.mem_neighborFinset u v).symm
  simp_rw [hmem, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp [G.card_neighborFinset_eq_degree]

private lemma card_edgeFinset_eq_sum_lt {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (G.edgeFinset.card : ℝ) =
      ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then (1 : ℝ) else 0 := by
  have hdeg := sum_adj_eq_sum_lt_add G (fun _ _ ↦ 1)
  simp_rw [sum_adj_const_one] at hdeg
  have htwice : ∑ u : Fin n, (G.degree u : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hrhs :
      (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then (1 : ℝ) + 1 else 0) =
        2 * ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  linarith

private lemma zagrebFirstIndex_eq_sum_lt {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (zagrebFirstIndex G : ℝ) =
      ∑ u : Fin n, ∑ v : Fin n,
        if u < v ∧ G.Adj u v then (G.degree u : ℝ) + G.degree v else 0 := by
  rw [← sum_adj_eq_sum_lt_add G (fun u _ ↦ (G.degree u : ℝ))]
  unfold zagrebFirstIndex
  push_cast
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsum : (∑ v : Fin n, if G.Adj u v then (G.degree u : ℝ) else 0) =
      (G.degree u : ℝ) * ∑ v : Fin n, if G.Adj u v then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  rw [hsum, sum_adj_const_one, sq]

private lemma card_posDegree_eq_sum_lt {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (∑ u : Fin n, if 0 < G.degree u then (1 : ℝ) else 0) =
      ∑ u : Fin n, ∑ v : Fin n,
        if u < v ∧ G.Adj u v then (G.degree u : ℝ)⁻¹ + (G.degree v : ℝ)⁻¹ else 0 := by
  rw [← sum_adj_eq_sum_lt_add G (fun u _ ↦ (G.degree u : ℝ)⁻¹)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsum : (∑ v : Fin n, if G.Adj u v then (G.degree u : ℝ)⁻¹ else 0) =
      (G.degree u : ℝ)⁻¹ * ∑ v : Fin n, if G.Adj u v then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  rw [hsum, sum_adj_const_one]
  by_cases h0 : 0 < G.degree u
  · have hne : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
    simp [h0, inv_mul_cancel₀ hne]
  · have hz : G.degree u = 0 := Nat.eq_zero_of_not_pos h0
    simp [hz]

/-- Monotonicity of `1 / a + 1 / b` vs `a * b` on `{1, 2, 3, 4}²`, written in `ℕ`. -/
private lemma mul_add_le_of_mul_lt_of_le_four_aux {a b c d : ℕ}
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hb4 : b ≤ 4)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (hd4 : d ≤ 4) (hlt : a * b < c * d) :
    (c + d) * (a * b) ≤ (a + b) * (c * d) := by
  have ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases ha with rfl | rfl | rfl | rfl
  · by_cases hc : c = 1
    · subst hc
      nlinarith
    · have hc2 : 2 ≤ c := by omega
      have hd2 : 2 ≤ d := by omega
      have hcd' : c + d ≤ c * d := by nlinarith
      nlinarith
  · have hc2 : 2 ≤ c := by nlinarith
    by_cases hc : c = 2
    · subst hc
      nlinarith
    · have hc' : c = 3 ∨ c = 4 := by omega
      have hd' : d = 3 ∨ d = 4 := by omega
      rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl <;> nlinarith
  · have hb' : b = 3 ∨ b = 4 := by omega
    have hc' : c = 3 ∨ c = 4 := by
      have : 3 ≤ c := by nlinarith
      omega
    have hd' : d = 3 ∨ d = 4 := by omega
    rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl <;>
      rcases hd' with rfl | rfl <;> omega
  · exfalso
    nlinarith

private lemma mul_add_le_of_mul_lt_of_le_four {a b c d : ℕ}
    (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb4 : b ≤ 4)
    (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hlt : a * b < c * d) :
    (c + d) * (a * b) ≤ (a + b) * (c * d) := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · exact mul_add_le_of_mul_lt_of_le_four_aux ha1 hab hb4 hc1 hcd hd4 hlt
  · simpa only [add_comm c d, mul_comm c d] using
      mul_add_le_of_mul_lt_of_le_four_aux ha1 hab hb4 hd1 hcd hc4 (by nlinarith)
  · simpa only [add_comm a b, mul_comm a b] using
      mul_add_le_of_mul_lt_of_le_four_aux hb1 hab ha4 hc1 hcd hd4 (by nlinarith)
  · simpa only [add_comm a b, mul_comm a b, add_comm c d, mul_comm c d] using
      mul_add_le_of_mul_lt_of_le_four_aux hb1 hab ha4 hd1 hcd hc4 (by nlinarith)

private lemma inv_add_inv_le_of_mul_lt {a b c d : ℕ}
    (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb4 : b ≤ 4)
    (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hlt : a * b < c * d) :
    ((c : ℝ)⁻¹ + (d : ℝ)⁻¹) ≤ ((a : ℝ)⁻¹ + (b : ℝ)⁻¹) := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
  have hc0 : (0 : ℝ) < c := Nat.cast_pos.mpr hc1
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have h1 : ((c : ℝ)⁻¹ + (d : ℝ)⁻¹) = (c + d : ℝ) / ((c : ℝ) * d) := by
    field_simp
    ring
  have h2 : ((a : ℝ)⁻¹ + (b : ℝ)⁻¹) = (a + b : ℝ) / ((a : ℝ) * b) := by
    field_simp
    ring
  rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast mul_add_le_of_mul_lt_of_le_four ha1 ha4 hb1 hb4 hc1 hc4 hd1 hd4 hlt

private lemma edge_pair_nonneg {a b c d : ℕ}
    (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb4 : b ≤ 4)
    (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (hd1 : 1 ≤ d) (hd4 : d ≤ 4) :
    0 ≤ (((a : ℝ)⁻¹ + (b : ℝ)⁻¹) - ((c : ℝ)⁻¹ + (d : ℝ)⁻¹)) *
      ((c : ℝ) * d - (a : ℝ) * b) := by
  rcases lt_trichotomy (a * b) (c * d) with hlt | heq | hgt
  · have hle := inv_add_inv_le_of_mul_lt ha1 ha4 hb1 hb4 hc1 hc4 hd1 hd4 hlt
    have hlt' : (a : ℝ) * b ≤ (c : ℝ) * d := by exact_mod_cast hlt.le
    exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hlt')
  · have heq' : (a : ℝ) * b = (c : ℝ) * d := by exact_mod_cast heq
    rw [heq', sub_self, mul_zero]
  · have hle := inv_add_inv_le_of_mul_lt hc1 hc4 hd1 hd4 ha1 ha4 hb1 hb4 hgt
    have hgt' : (c : ℝ) * d ≤ (a : ℝ) * b := by exact_mod_cast hgt.le
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hgt')

private lemma sum_edge_diff_prod_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a b : Fin n → Fin n → ℝ) :
    (∑ u₁ : Fin n, ∑ v₁ : Fin n, if u₁ < v₁ ∧ G.Adj u₁ v₁ then
      ∑ u₂ : Fin n, ∑ v₂ : Fin n, if u₂ < v₂ ∧ G.Adj u₂ v₂ then
        (a u₁ v₁ - a u₂ v₂) * (b u₂ v₂ - b u₁ v₁) else 0 else 0) =
      2 * ((∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then a u v else 0) *
          (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then b u v else 0) -
        (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then (1 : ℝ) else 0) *
          (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then a u v * b u v else 0)) := by
  have hm_sum : ∀ (c : ℝ) (f : Fin n → Fin n → ℝ),
      (∑ u₂ : Fin n, ∑ v₂ : Fin n, if u₂ < v₂ ∧ G.Adj u₂ v₂ then c * f u₂ v₂ else 0) =
      c * ∑ u₂ : Fin n, ∑ v₂ : Fin n, if u₂ < v₂ ∧ G.Adj u₂ v₂ then f u₂ v₂ else 0 := by
    intro c f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
    split_ifs <;> ring
  have h1 : ∀ u₁ v₁ : Fin n,
      (∑ u₂ : Fin n, ∑ v₂ : Fin n, if u₂ < v₂ ∧ G.Adj u₂ v₂ then
        (a u₁ v₁ - a u₂ v₂) * (b u₂ v₂ - b u₁ v₁) else 0) =
      a u₁ v₁ * (∑ u₂ : Fin n, ∑ v₂ : Fin n, if u₂ < v₂ ∧ G.Adj u₂ v₂ then b u₂ v₂ else 0) +
      b u₁ v₁ * (∑ u₂ : Fin n, ∑ v₂ : Fin n, if u₂ < v₂ ∧ G.Adj u₂ v₂ then a u₂ v₂ else 0) -
      (a u₁ v₁ * b u₁ v₁) *
        (∑ u₂ : Fin n, ∑ v₂ : Fin n, if u₂ < v₂ ∧ G.Adj u₂ v₂ then (1 : ℝ) else 0) -
      (∑ u₂ : Fin n, ∑ v₂ : Fin n,
        if u₂ < v₂ ∧ G.Adj u₂ v₂ then a u₂ v₂ * b u₂ v₂ else 0) := by
    intro u₁ v₁
    have hexp : ∀ u₂ v₂ : Fin n,
        (if u₂ < v₂ ∧ G.Adj u₂ v₂ then
          (a u₁ v₁ - a u₂ v₂) * (b u₂ v₂ - b u₁ v₁) else 0) =
        (if u₂ < v₂ ∧ G.Adj u₂ v₂ then a u₁ v₁ * b u₂ v₂ else 0) +
        (if u₂ < v₂ ∧ G.Adj u₂ v₂ then b u₁ v₁ * a u₂ v₂ else 0) -
        (if u₂ < v₂ ∧ G.Adj u₂ v₂ then (a u₁ v₁ * b u₁ v₁) * 1 else 0) -
        (if u₂ < v₂ ∧ G.Adj u₂ v₂ then a u₂ v₂ * b u₂ v₂ else 0) := by
      intro u₂ v₂
      split_ifs <;> ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hm_sum]
  set Sa := ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then a u v else 0
  set Sb := ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then b u v else 0
  set S1 := ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then (1 : ℝ) else 0
  set Sab := ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then a u v * b u v else 0
  have h2 : (∑ u₁ : Fin n, ∑ v₁ : Fin n, if u₁ < v₁ ∧ G.Adj u₁ v₁ then
      a u₁ v₁ * Sb + b u₁ v₁ * Sa - (a u₁ v₁ * b u₁ v₁) * S1 - Sab else 0) =
      Sa * Sb + Sb * Sa - Sab * S1 - S1 * Sab := by
    have hc : ∀ (f : Fin n → Fin n → ℝ) (k : ℝ),
        (∑ u₁ : Fin n, ∑ v₁ : Fin n,
          if u₁ < v₁ ∧ G.Adj u₁ v₁ then f u₁ v₁ * k else 0) =
        (∑ u₁ : Fin n, ∑ v₁ : Fin n,
          if u₁ < v₁ ∧ G.Adj u₁ v₁ then f u₁ v₁ else 0) * k := by
      intro f k
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun v₁ _ ↦ ?_
      split_ifs <;> ring
    have ha' : (∑ u₁ : Fin n, ∑ v₁ : Fin n,
        if u₁ < v₁ ∧ G.Adj u₁ v₁ then
          a u₁ v₁ * Sb + b u₁ v₁ * Sa - (a u₁ v₁ * b u₁ v₁) * S1 - Sab else 0) =
        (∑ u₁ : Fin n, ∑ v₁ : Fin n,
          if u₁ < v₁ ∧ G.Adj u₁ v₁ then a u₁ v₁ * Sb else 0) +
        (∑ u₁ : Fin n, ∑ v₁ : Fin n,
          if u₁ < v₁ ∧ G.Adj u₁ v₁ then b u₁ v₁ * Sa else 0) -
        (∑ u₁ : Fin n, ∑ v₁ : Fin n,
          if u₁ < v₁ ∧ G.Adj u₁ v₁ then (a u₁ v₁ * b u₁ v₁) * S1 else 0) -
        (∑ u₁ : Fin n, ∑ v₁ : Fin n,
          if u₁ < v₁ ∧ G.Adj u₁ v₁ then (1 : ℝ) * Sab else 0) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun v₁ _ ↦ ?_
      split_ifs <;> ring
    rw [ha', hc a Sb, hc b Sa, hc (fun u v ↦ a u v * b u v) S1, hc (fun _ _ ↦ 1) Sab]
  calc (∑ u₁ : Fin n, ∑ v₁ : Fin n, if u₁ < v₁ ∧ G.Adj u₁ v₁ then
        ∑ u₂ : Fin n, ∑ v₂ : Fin n, if u₂ < v₂ ∧ G.Adj u₂ v₂ then
          (a u₁ v₁ - a u₂ v₂) * (b u₂ v₂ - b u₁ v₁) else 0 else 0)
      = ∑ u₁ : Fin n, ∑ v₁ : Fin n, if u₁ < v₁ ∧ G.Adj u₁ v₁ then
          a u₁ v₁ * Sb + b u₁ v₁ * Sa - (a u₁ v₁ * b u₁ v₁) * S1 - Sab else 0 := by
        refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun v₁ _ ↦ ?_
        split_ifs
        · exact h1 u₁ v₁
        · rfl
    _ = Sa * Sb + Sb * Sa - Sab * S1 - S1 * Sab := h2
    _ = 2 * (Sa * Sb - S1 * Sab) := by ring

end Helpers

/-- **Hansen–Vukičević Zagreb index inequality for chemical graphs.** Let $G$ be a finite simple
graph on $n \ge 1$ vertices with $m \ge 1$ edges and vertex degrees $d_v$. If $G$ is a chemical
graph, that is $d_v \le 4$ for every vertex $v$, then

$$\frac{M_1(G)}{n} \le \frac{M_2(G)}{m},$$

as real numbers, where $M_1 = \sum_v d_v^2$ and $M_2 = \sum_{uv \in E(G)} d_u d_v$. The
statement allows isolated vertices and several connected components.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (Theorem 2.1, p. 582), which states
the inequality for all chemical graphs, crediting P. Hansen and D. Vukičević (2007);
S. Stevanović, *On a relation between the Zagreb indices*, Croatica Chemica Acta 84(1) (2011)
17–19, https://doi.org/10.5562/cca1579 (p. 17), which states the inequality for connected
graphs and reports it proved for chemical graphs. The statement above, like Liu and You's, has
no connectivity hypothesis. -/
public theorem zagrebFirstIndex_div_le_zagrebSecondIndex_div_of_degree_le_four (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 1 ≤ n) (hm : 1 ≤ G.edgeFinset.card)
    (hchem : ∀ v : Fin n, G.degree v ≤ 4) :
    (zagrebFirstIndex G : ℝ) / n ≤ (zagrebSecondIndex G : ℝ) / G.edgeFinset.card := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < G.edgeFinset.card := by exact_mod_cast hm
  rw [div_le_div_iff₀ hn0 hm0]
  let a : Fin n → Fin n → ℝ := fun u v ↦ (G.degree u : ℝ)⁻¹ + (G.degree v : ℝ)⁻¹
  let b : Fin n → Fin n → ℝ := fun u v ↦ (G.degree u : ℝ) * G.degree v
  have hadjPos : ∀ {u v : Fin n}, G.Adj u v → 1 ≤ G.degree u ∧ 1 ≤ G.degree v := by
    intro u v huv
    exact ⟨Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩,
      Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩⟩
  have hnonneg : 0 ≤ ∑ u₁ : Fin n, ∑ v₁ : Fin n, if u₁ < v₁ ∧ G.Adj u₁ v₁ then
      ∑ u₂ : Fin n, ∑ v₂ : Fin n, if u₂ < v₂ ∧ G.Adj u₂ v₂ then
        (a u₁ v₁ - a u₂ v₂) * (b u₂ v₂ - b u₁ v₁) else 0 else 0 := by
    refine Finset.sum_nonneg fun u₁ _ ↦ Finset.sum_nonneg fun v₁ _ ↦ ?_
    split_ifs with h₁
    · refine Finset.sum_nonneg fun u₂ _ ↦ Finset.sum_nonneg fun v₂ _ ↦ ?_
      split_ifs with h₂
      · obtain ⟨hu₁, hv₁⟩ := hadjPos h₁.2
        obtain ⟨hu₂, hv₂⟩ := hadjPos h₂.2
        exact edge_pair_nonneg hu₁ (hchem u₁) hv₁ (hchem v₁) hu₂ (hchem u₂) hv₂ (hchem v₂)
      · exact le_rfl
    · exact le_rfl
  rw [sum_edge_diff_prod_eq] at hnonneg
  have hSab : (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then a u v * b u v else 0) =
      (zagrebFirstIndex G : ℝ) := by
    rw [zagrebFirstIndex_eq_sum_lt]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with huv
    · obtain ⟨hu1, hv1⟩ := hadjPos huv.2
      have hu0 : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hv0 : (G.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [a, b]
      field_simp
      ring
    · rfl
  have hSb : (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then b u v else 0) =
      (zagrebSecondIndex G : ℝ) := by
    unfold zagrebSecondIndex
    push_cast
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp [b]
  have hnPos : (∑ u : Fin n, if 0 < G.degree u then (1 : ℝ) else 0) ≤ n := by
    calc (∑ u : Fin n, if 0 < G.degree u then (1 : ℝ) else 0)
        ≤ ∑ _u : Fin n, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ by split_ifs <;> norm_num
      _ = n := by simp
  have hm2 : (0 : ℝ) ≤ zagrebSecondIndex G := Nat.cast_nonneg _
  rw [← card_posDegree_eq_sum_lt, ← card_edgeFinset_eq_sum_lt, hSab, hSb] at hnonneg
  nlinarith

/-- **Equality for regular graphs.** If a finite simple graph $G$ on $n \ge 1$ vertices with
$m \ge 1$ edges is $d$-regular, then $M_1(G)/n = M_2(G)/m$. The statement has no bound on $d$.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (Theorem 2.1, p. 582), which states
equality for chemical graphs in which every edge joins vertices with the same pair of degrees,
crediting P. Hansen and D. Vukičević (2007). The source does not prove the case $d > 4$. -/
public theorem zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (hn : 1 ≤ n)
    (hm : 1 ≤ G.edgeFinset.card) (hreg : G.IsRegularOfDegree d) :
    (zagrebFirstIndex G : ℝ) / n = (zagrebSecondIndex G : ℝ) / G.edgeFinset.card := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (G.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1 : (zagrebFirstIndex G : ℝ) = n * (d : ℝ) ^ 2 := by
    unfold zagrebFirstIndex
    push_cast
    simp_rw [hreg.degree_eq]
    simp
  have hM2 : (zagrebSecondIndex G : ℝ) = (G.edgeFinset.card : ℝ) * (d : ℝ) ^ 2 := by
    calc (zagrebSecondIndex G : ℝ)
        = ∑ u : Fin n, ∑ v : Fin n,
            if u < v ∧ G.Adj u v then (G.degree u : ℝ) * G.degree v else 0 := by
          unfold zagrebSecondIndex
          push_cast
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ u : Fin n, ∑ v : Fin n,
            if u < v ∧ G.Adj u v then (1 : ℝ) * (d : ℝ) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs
          · simp only [hreg.degree_eq, one_mul, sq]
          · rfl
      _ = (G.edgeFinset.card : ℝ) * (d : ℝ) ^ 2 := by
          rw [card_edgeFinset_eq_sum_lt, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs <;> ring
  rw [hM1, hM2]
  field_simp

/-- **Equality for semiregular bipartite graphs.** Let $G$ be a finite simple graph on $n \ge 1$
vertices with $m \ge 1$ edges whose vertices split into a set $A$ of vertices of degree $a$ and
its complement, of vertices of degree $b$, such that every edge joins a vertex of $A$ to a
vertex outside $A$. Then $M_1(G)/n = M_2(G)/m$. The statement has no bound on $a$ or $b$.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (Theorem 2.1, p. 582), which states
equality for chemical graphs in which every edge joins vertices with the same pair of degrees,
crediting P. Hansen and D. Vukičević (2007). The source does not prove the case of degrees above
$4$. -/
public theorem zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℕ) (A : Set (Fin n))
    (hn : 1 ≤ n) (hm : 1 ≤ G.edgeFinset.card) (hA : ∀ v ∈ A, G.degree v = a)
    (hB : ∀ v ∉ A, G.degree v = b) (hbip : ∀ u v : Fin n, G.Adj u v → (u ∈ A ↔ v ∉ A)) :
    (zagrebFirstIndex G : ℝ) / n = (zagrebSecondIndex G : ℝ) / G.edgeFinset.card := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (G.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Afin : Finset (Fin n) := Finset.univ.filter fun v ↦ v ∈ A
  let Bfin : Finset (Fin n) := Finset.univ.filter fun v ↦ v ∉ A
  have hnSplit : (n : ℝ) = Afin.card + Bfin.card := by
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun v ↦ v ∈ A)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    exact_mod_cast hcard.symm
  have hsumA : (Afin.card : ℝ) * a = G.edgeFinset.card := by
    have h1 : (∑ u : Fin n, ∑ v : Fin n,
        if G.Adj u v then (if u ∈ A then (1 : ℝ) else 0) else 0) = (Afin.card : ℝ) * a := by
      calc (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (if u ∈ A then (1 : ℝ) else 0) else 0)
          = ∑ u : Fin n, if u ∈ A then
              ∑ v : Fin n, if G.Adj u v then (1 : ℝ) else 0 else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            by_cases hu : u ∈ A <;> simp [hu]
        _ = ∑ u : Fin n, if u ∈ A then (G.degree u : ℝ) else 0 := by
            simp_rw [sum_adj_const_one]
        _ = ∑ u ∈ Afin, (a : ℝ) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [hA u (Finset.mem_filter.mp hu).2]
        _ = (Afin.card : ℝ) * a := by simp
    have h2 : (∑ u : Fin n, ∑ v : Fin n,
        if G.Adj u v then (if u ∈ A then (1 : ℝ) else 0) else 0) = G.edgeFinset.card := by
      rw [sum_adj_eq_sum_lt_add G (fun u _ ↦ if u ∈ A then (1 : ℝ) else 0),
        card_edgeFinset_eq_sum_lt]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases huv : u < v ∧ G.Adj u v
      · have hiff := hbip u v huv.2
        by_cases hu : u ∈ A
        · have hv : v ∉ A := hiff.mp hu
          simp [huv, hu, hv]
        · have hv : v ∈ A := by tauto
          simp [huv, hu, hv]
      · simp [huv]
    exact h1.symm.trans h2
  have hsumB : (Bfin.card : ℝ) * b = G.edgeFinset.card := by
    have hdegAll : (∑ u : Fin n, (G.degree u : ℝ)) =
        (Afin.card : ℝ) * a + (Bfin.card : ℝ) * b := by
      calc (∑ u : Fin n, (G.degree u : ℝ))
          = (∑ u ∈ Afin, (G.degree u : ℝ)) + (∑ u ∈ Bfin, (G.degree u : ℝ)) := by
            exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ u ∈ A)
              (fun u ↦ (G.degree u : ℝ))).symm
        _ = (∑ u ∈ Afin, (a : ℝ)) + (∑ u ∈ Bfin, (b : ℝ)) := by
            congr 1
            · exact Finset.sum_congr rfl fun u hu ↦ by rw [hA u (Finset.mem_filter.mp hu).2]
            · exact Finset.sum_congr rfl fun u hu ↦ by rw [hB u (Finset.mem_filter.mp hu).2]
        _ = (Afin.card : ℝ) * a + (Bfin.card : ℝ) * b := by simp
    have htwice : (∑ u : Fin n, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    linarith
  have hM1 : (zagrebFirstIndex G : ℝ) = (n : ℝ) * ((a : ℝ) * b) := by
    calc (zagrebFirstIndex G : ℝ)
        = ∑ u : Fin n, (G.degree u : ℝ) ^ 2 := by unfold zagrebFirstIndex; push_cast; rfl
      _ = (∑ u ∈ Afin, (G.degree u : ℝ) ^ 2) + (∑ u ∈ Bfin, (G.degree u : ℝ) ^ 2) := by
          exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ u ∈ A)
            (fun u ↦ (G.degree u : ℝ) ^ 2)).symm
      _ = (∑ _u ∈ Afin, (a : ℝ) ^ 2) + (∑ _u ∈ Bfin, (b : ℝ) ^ 2) := by
          congr 1
          · exact Finset.sum_congr rfl fun u hu ↦ by rw [hA u (Finset.mem_filter.mp hu).2]
          · exact Finset.sum_congr rfl fun u hu ↦ by rw [hB u (Finset.mem_filter.mp hu).2]
      _ = ((Afin.card : ℝ) * a) * a + ((Bfin.card : ℝ) * b) * b := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
      _ = (G.edgeFinset.card : ℝ) * a + (G.edgeFinset.card : ℝ) * b := by rw [hsumA, hsumB]
      _ = (Bfin.card : ℝ) * b * a + (Afin.card : ℝ) * a * b := by rw [hsumA, hsumB]
      _ = (n : ℝ) * ((a : ℝ) * b) := by rw [hnSplit]; ring
  have hM2 : (zagrebSecondIndex G : ℝ) = (G.edgeFinset.card : ℝ) * ((a : ℝ) * b) := by
    calc (zagrebSecondIndex G : ℝ)
        = ∑ u : Fin n, ∑ v : Fin n,
            if u < v ∧ G.Adj u v then (G.degree u : ℝ) * G.degree v else 0 := by
          unfold zagrebSecondIndex
          push_cast
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ u : Fin n, ∑ v : Fin n,
            if u < v ∧ G.Adj u v then (1 : ℝ) * ((a : ℝ) * b) else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs with huv
          · have hiff := hbip u v huv.2
            by_cases hu : u ∈ A
            · have hv : v ∉ A := hiff.mp hu
              rw [hA u hu, hB v hv, one_mul]
            · have hv : v ∈ A := by tauto
              rw [hB u hu, hA v hv, one_mul, mul_comm]
          · rfl
      _ = (G.edgeFinset.card : ℝ) * ((a : ℝ) * b) := by
          rw [card_edgeFinset_eq_sum_lt, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs <;> ring
  rw [hM1, hM2]
  field_simp

/-- **The inequality is not valid for all graphs.** For the disjoint union $K_{1,5} \cup K_3$
of the star $K_{1,5}$ and the triangle $K_3$, with $n = 9$ vertices, $m = 8$ edges and a vertex
of degree $5$, one has $M_1 = 42$ and $M_2 = 37$, so that

$$\frac{M_2}{m} = \frac{37}{8} < \frac{14}{3} = \frac{M_1}{n}.$$

Source: S. Stevanović, *On a relation between the Zagreb indices*, Croatica Chemica Acta 84(1)
(2011) 17–19, https://doi.org/10.5562/cca1579 (p. 18), which gives $K_{1,5} \cup K_3$ as the
smallest counterexample, found by P. Hansen and D. Vukičević; B. Liu and Z. You, *A survey on
comparing Zagreb indices*, MATCH Communications in Mathematical and in Computer Chemistry 65
(2011) 581–593 (p. 583). The values of $M_1$, $M_2$ and $m$ are computed here. -/
public theorem zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph :
    zagrebFirstIndex starK15UnionTriangleGraph = 42 ∧
      zagrebSecondIndex starK15UnionTriangleGraph = 37 ∧
      starK15UnionTriangleGraph.edgeFinset.card = 8 ∧
      (∃ v : Fin 9, 4 < starK15UnionTriangleGraph.degree v) ∧
      (zagrebSecondIndex starK15UnionTriangleGraph : ℝ) /
          starK15UnionTriangleGraph.edgeFinset.card <
        (zagrebFirstIndex starK15UnionTriangleGraph : ℝ) / 9 := by
  have hM1 : zagrebFirstIndex starK15UnionTriangleGraph = 42 := by decide +kernel
  have hM2 : zagrebSecondIndex starK15UnionTriangleGraph = 37 := by decide +kernel
  have hm : starK15UnionTriangleGraph.edgeFinset.card = 8 := by decide +kernel
  have hdeg : 4 < starK15UnionTriangleGraph.degree 0 := by decide
  refine ⟨hM1, hM2, hm, ⟨0, hdeg⟩, ?_⟩
  rw [hM1, hM2, hm]
  norm_num

end WantedExt.Chemistry.ChemicalGraphTheory
