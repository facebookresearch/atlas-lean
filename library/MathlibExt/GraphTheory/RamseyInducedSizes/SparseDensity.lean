/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.SparseTraceBound
public import MathlibExt.GraphTheory.RamseyInducedSizes.Incidences
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Density forced by bounds on homogeneous sets

Discarding high-degree vertices gives a graph where the neighbourhoods into a maximum
independent set have small traces at a positive proportion of the vertices.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- In a graph on `N` vertices with clique and independence numbers below `L`, if every degree
is at most `8 N / k` for `k ≥ 100`, then `N / 2 - L ≤ (e k)^(2 ⌈20 L / k⌉)`. -/
public theorem bounded_degree_trace {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : ℕ} {k : ℝ} (hk : 100 ≤ k) (hcl : G.cliqueNum < L) (hin : G.indepNum < L)
    (hdeg : ∀ v, k * ((univ.filter (G.Adj v)).card : ℝ) ≤ 8 * Fintype.card V) :
    (Fintype.card V : ℝ) / 2 - L ≤ (Real.exp 1 * k) ^ (2 * ⌈20 * (L : ℝ) / k⌉₊) := by
  classical
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  let d (v : V) := (I.filter (G.Adj v)).card
  let n := Fintype.card V
  let s := ⌈20 * (L : ℝ) / k⌉₊
  have hIc : I.card ≤ L := hI.isIndepSet.card_le_indepNum.trans hin.le
  have hk0 : 0 < k := by linarith
  have hL : 0 < L := Nat.zero_le _ |>.trans_lt hcl
  have hs0 : 0 < s := Nat.ceil_pos.mpr (by positivity)
  have hs : 20 * (L : ℝ) ≤ (s : ℝ) * k := (div_le_iff₀ hk0).mp (Nat.le_ceil _)
  have htotal : k * ∑ v, (d v : ℝ) ≤ (I.card : ℝ) * (8 * n) := by
    have hx := entries_swap G.Adj (fun ⦃_ _⦄ h => G.adj_symm h) univ I
    simp only [entries_eq_sum] at hx
    calc
      _ = ∑ i ∈ I, k * ((univ.filter (G.Adj i)).card : ℝ) := by
        rw [← mul_sum]
        congr 1
        exact_mod_cast hx
      _ ≤ ∑ _i ∈ I, (8 * n : ℝ) := sum_le_sum fun i _ => hdeg i
      _ = _ := by simp
  have hsum : (∑ v, (d v : ℝ)) ≤ (s : ℝ) / 2 * n := by
    apply le_of_mul_le_mul_left (a := k) _ hk0
    nlinarith only [htotal, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hIc : (I.card : ℝ) ≤ L)
      (Nat.cast_nonneg (α := ℝ) n), mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg (α := ℝ) n)]
  let W := univ.filter fun v => (d v : ℝ) < s
  have hhalf : (n : ℝ) ≤ 2 * W.card :=
    half_le_card_light univ d (Nat.cast_pos.mpr hs0) (by simpa only [card_univ] using hsum)
  have hz := sparse_trace_card_bound G I (W \ I) hL hk hI.isIndepSet hI.maximum hIc
    disjoint_sdiff_self_right (fun S _ hS => hS.card_le_cliqueNum.trans_lt hcl)
    (fun v hv => by
      have ha : d v < s := Nat.cast_lt.mp
        (show (d v : ℝ) < s from (mem_filter.mp (mem_sdiff.mp hv).1).2)
      exact lt_of_eq_of_lt (congrArg Finset.card (filter_congr_decidable ..)) ha)
  have hrem : W.card ≤ (W \ I).card + I.card := by have he := le_card_sdiff I W; omega
  linarith only [hhalf, hz, (Nat.cast_le.mpr hIc : (I.card : ℝ) ≤ L),
    (show (W.card : ℝ) ≤ (W \ I).card + I.card by exact_mod_cast hrem)]

private theorem indepNum_induced_le {V : Type*} [Finite V] (G : SimpleGraph V) (W : Set V) :
    (G.induce W).indepNum ≤ G.indepNum := by
  have hc : (G.induce W)ᶜ = Gᶜ.induce W := by
    ext a b
    simp only [SimpleGraph.compl_adj, SimpleGraph.induce_adj, ne_eq, Subtype.ext_iff]
  rw [← SimpleGraph.cliqueNum_compl, hc, ← SimpleGraph.cliqueNum_compl (G := G)]
  exact SimpleGraph.cliqueNum_induce_le W

/-- If the clique and independence numbers of a finite graph are below `L`, an induced set `X`
with at most `X.card ^ 2 / k` undirected edges, counted as at most `2 X.card ^ 2 / k` ordered
adjacencies, satisfies `X.card / 4 - L ≤ (e k)^(2 ⌈20 L / k⌉)` for `k ≥ 100`. -/
public theorem sparse_induced_card_bound {V : Type*} [Finite V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) {L : ℕ} {k : ℝ} (hk : 100 ≤ k)
    (hcl : G.cliqueNum < L) (hin : G.indepNum < L)
    (hsparse : k * (entries G.Adj X X : ℝ) ≤ 2 * (X.card : ℝ) ^ 2) :
    (X.card : ℝ) / 4 - L ≤ (Real.exp 1 * k) ^ (2 * ⌈20 * (L : ℝ) / k⌉₊) := by
  classical
  have hk0 : 0 < k := by linarith
  obtain hzero | hne := X.eq_empty_or_nonempty
  · subst X
    simp only [card_empty, Nat.cast_zero, zero_div, zero_sub]
    exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (by positivity)
  let N := X.card
  let d (v : V) := (X.filter (G.Adj v)).card
  let t : ℝ := 4 * N / k
  have hn : 0 < N := card_pos.mpr hne
  have ht : 0 < t := by dsimp only [t]; positivity
  have hs : k * ∑ v ∈ X, (d v : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
    simpa only [entries_eq_sum, Nat.cast_sum, d, N] using hsparse
  have hmass : (∑ v ∈ X, (d v : ℝ)) ≤ t / 2 * X.card := by
    apply le_of_mul_le_mul_left (a := k) _ hk0
    have he : k * (t / 2 * X.card) = 2 * (N : ℝ) ^ 2 := by
      dsimp only [t, N]
      field_simp
      ring
    rw [he]
    exact hs
  let W := X.filter fun v => (d v : ℝ) < t
  let H := G.induce (W : Set V)
  have hW : (N : ℝ) ≤ 2 * W.card := half_le_card_light X d ht hmass
  have hdeg (v : ↥W) : k * ((univ.filter (H.Adj v)).card : ℝ) ≤ 8 * Fintype.card ↥W := by
    have hsub : (univ.filter (H.Adj v)).card ≤ d v.val := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro u hu
      exact mem_filter.mpr ⟨(mem_filter.mp u.property).1, (mem_filter.mp hu).2⟩
    have hv : (d v.val : ℝ) < 4 * N / k := (mem_filter.mp v.property).2
    have hc := (lt_div_iff₀ hk0).mp hv
    rw [Fintype.card_coe]
    nlinarith only [hW, hc, mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsub :
      ((univ.filter (H.Adj v)).card : ℝ) ≤ d v.val) hk0.le]
  have hlocal := bounded_degree_trace H hk ((SimpleGraph.cliqueNum_induce_le _).trans_lt hcl)
    ((indepNum_induced_le G _).trans_lt hin) hdeg
  change (Fintype.card ↥W : ℝ) / 2 - L ≤ _ at hlocal
  rw [Fintype.card_coe W] at hlocal
  change (N : ℝ) / 4 - L ≤ _
  linarith only [hW, hlocal]

end MathlibExt.GraphTheory.RamseyInducedSizes
