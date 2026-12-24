/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LocalConnectionShortcutDiameter
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic

/-! # A four-player equilibrium where the rounding matters

Source: Éva Tardos and Tom Wexler, [*Network Formation Games and the Potential Function Method*](http://www.cs.cornell.edu/people/eva/agtchap19.pdf), in Nisan et al., *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.2.3, Theorem 19.5, pp. 490–491, for the diameter question, and p. 489, where the chapter notes (pointing to Exercise 19.3) that for α < 1 the complete graph is the only equilibrium (not read; unverified). The four-player example and its complete deviation check are proved here; the low-price specialization is derived here from `endpoint_shortcut_bound`.
-/

open MathlibExt.GameTheory.LocalConnection Finset SimpleGraph
open scoped NNReal ENNReal

-- 1 pays for the links to 0 and 2, and 2 pays for the link to 3. All unilateral deviations
-- are checked, not just purchases that preserve the original links.
private def four : Profile (Fin 4) := fun u => univ.filter (fun v =>
  (u = 1 ∧ (v.val = 0 ∨ v.val = 2)) ∨ (u = 2 ∧ v.val = 3))

private instance (s : Profile (Fin 4)) (x y : Fin 4) : Decidable (buys s x y) :=
  if h : y ≠ x then decidable_of_iff (⟨y, h⟩ ∈ s x) ⟨fun ha => ⟨h, ha⟩, fun ⟨_, ha⟩ => ha⟩
  else isFalse (fun ⟨hne, _⟩ => h hne)

private instance (s : Profile (Fin 4)) : DecidableRel (network s).Adj := fun x y =>
  inferInstanceAs (Decidable (buys s x y ∨ buys s y x))

private lemma four_graph : network four = pathGraph 4 := by
  ext x y; exact (by decide : ∀ u v, (network four).Adj u v ↔ (pathGraph 4).Adj u v) x y

-- Truncate extended distances at three to get a computable lower bound on every deviation,
-- including a deviation that disconnects the buyer. On the original path it is exact.
private def truncated (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (x y : Fin 4) : ℕ :=
  if x = y then 0 else if G.Adj x y then 1 else if ∃ z, G.Adj x z ∧ G.Adj y z then 2 else 3

private lemma truncate_eq (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (x y : Fin 4) :
    (truncated G x y : ℕ∞) = min 3 (G.edist x y) := by
  by_cases eq : x = y
  · subst y; simp [truncated]
  by_cases adj : G.Adj x y
  · simp [truncated, eq, adj, edist_eq_one_iff_adj.mpr adj]
  by_cases two : ∃ z, G.Adj x z ∧ G.Adj y z
  · have hh : G.edist x y = 2 := edist_eq_two_iff.mpr ⟨eq, adj, two⟩
    simp [truncated, eq, adj, two, hh]; decide
  have h0 : G.edist x y ≠ 0 := edist_eq_zero_iff.not.mpr eq
  have h1 := edist_eq_one_iff_adj.not.mpr adj
  have h2 : G.edist x y ≠ 2 := fun e => two (edist_eq_two_iff.mp e).2.2
  have lb : 3 ≤ G.edist x y := by
    generalize G.edist x y = z at *
    induction z using ENat.recTopCoe with
    | top => exact le_top
    | coe k =>
      have hn0 : k ≠ 0 := by exact_mod_cast h0
      have hn1 : k ≠ 1 := by exact_mod_cast h1
      have hn2 : k ≠ 2 := by exact_mod_cast h2
      exact_mod_cast (show 3 ≤ k by omega)
  simp [truncated, eq, adj, two, min_eq_left lb]

private def lower (s : Profile (Fin 4)) (u : Fin 4) :=
  2 * (s u).card + ∑ v, truncated (network s) u v

private lemma lower_le (s : Profile (Fin 4)) (u : Fin 4) :
    (lower s u : ℝ≥0∞) ≤ playerCost 2 s u := by
  simp only [lower, playerCost, distanceCost, Nat.cast_add, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_ofNat, ENNReal.coe_ofNat]
  apply add_le_add_right; apply sum_le_sum; intro v _
  rw [ENat.natCast_le_toENNReal, truncate_eq]; exact min_le_right ..

private lemma original (u : Fin 4) : playerCost 2 four u = (lower four u : ℝ≥0∞) := by
  have hc : (network four).Connected := four_graph ▸ connected_pathGraph.mpr (by decide)
  simp only [lower, playerCost, distanceCost, Nat.cast_add, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_ofNat, ENNReal.coe_ofNat]
  congr 1; apply sum_congr rfl; intro v _
  obtain ⟨p, hp, plen⟩ := hc.exists_path_of_dist u v
  have h : (network four).dist u v ≤ 3 := by
    have := hp.length_lt; rw [plen, Fintype.card_fin] at this; omega
  have he : (network four).edist u v ≤ 3 := by
    rw [← (hc.preconnected u v).coe_dist_eq_edist]; exact_mod_cast h
  exact congrArg ENat.toENNReal ((truncate_eq (network four) u v).trans (min_eq_right he)).symm

private lemma stable_four (u : Fin 4) (t : Strategy (Fin 4) u) :
    playerCost 2 four u ≤ playerCost 2 (Function.update four u t) u := by
  have h := (by decide : ∀ x, ∀ b : Strategy (Fin 4) x,
    lower four x ≤ lower (Function.update four x b) x) u t
  rw [original]; exact (Nat.cast_le.mpr h).trans (lower_le _ _)

-- At price 2, distance 3 saturates the discrete bound but exceeds twice the square root.
example : (network four).dist 0 3 = 3 ∧ 2 * Real.sqrt (2 : ℝ) < 3 ∧
    (∀ u t, playerCost 2 four u ≤ playerCost 2 (Function.update four u t) u) := by
  refine ⟨?_, ?_, stable_four⟩
  · have hc : (network four).Connected := four_graph ▸ connected_pathGraph.mpr (by decide)
    obtain ⟨p, hp, plen⟩ := hc.exists_path_of_dist 0 3
    have hlt := hp.length_lt
    rw [plen, Fintype.card_fin] at hlt
    have h := truncate_eq (network four) 0 3
    rw [show truncated (network four) 0 3 = 3 by decide,
      ← (hc.preconnected 0 3).coe_dist_eq_edist] at h
    have H : (3 : ℕ∞) ≤ (network four).dist 0 3 := h.trans_le (min_le_right ..)
    have lb : 3 ≤ (network four).dist 0 3 := by exact_mod_cast H
    omega
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

-- For price below one, even distance two would make buying a direct link strictly cheaper.
example {V : Type*} [Fintype V] [DecidableEq V] (α : ℝ≥0) (hα : α < 1) (s : Profile V)
    (hs : ∀ u t, playerCost α s u ≤ playerCost α (Function.update s u t) u) (u v : V) :
    (network s).dist u v ≤ 1 := by
  have h := endpoint_shortcut_bound α s hs u v
  let d := (network s).dist u v
  change (((d / 2) * ((d + 1) / 2) : ℕ) : ℝ) ≤ α at h
  have hprice : (α : ℝ) < 1 := hα
  by_contra! hn
  have hpos : 0 < (d / 2) * ((d + 1) / 2) := Nat.mul_pos (by change 1 < d at hn; omega) (by omega)
  have hr : (1 : ℝ) ≤ ((d / 2) * ((d + 1) / 2) : ℕ) := by exact_mod_cast hpos
  linarith
