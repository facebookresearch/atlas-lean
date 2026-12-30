/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.ControlledSample
import MathlibExt.GraphTheory.RamseyInducedSizes.DegreeQuantiles
import MathlibExt.GraphTheory.RamseyInducedSizes.HalfSamples
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Sampling separated degree sums while preserving large test sets

Low and high degree quantiles avoid the initial sample. If their internal scores cancel the
cross-edge discrepancy on the full sample, reversing the two groups and passing to a suitable
half sample recovers a discrepancy while retaining the test sets.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Sample `2l` vertices of a rich set `U` of size `N`, where `2 (3s + 2l) ≤ N` and `s,l > 0`.
Assume `d ≥ q > 0`, `0 < η ≤ 1/q²`, and `η N ≤ 2l`. The test sets in `F` have size at least
`δ N` inside `U`, where `δ ≥ 0`, and the indicated full- and half-sample union bounds are below
one half. Then two disjoint size-`s` groups admit a disjoint sample of size `l` or `2l` capturing
at least `δ l / 4` of each test set. For any internal score `E` and `α ≥ 0`, their score difference
(internal score plus `α` times the edges to the sample) is at least `α (s²/B - s)/4`, where
`B = 4 (2b + 20 N/(η √N))` bounds the degree multiplicities in the quantile step. -/
public theorem discrepancy_reservoir {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (F : Finset (Finset V)) (E : Finset V → ℝ)
    {s l d q b : ℕ} (hr : RichOn G U d q b) (hq : 0 < q) (hd : q ≤ d) (hs : 0 < s) (hl : 0 < l)
    (hspace : 2 * (3 * s + 2 * l) ≤ U.card) {η δ α : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (heta : (q : ℝ) ^ 2 * η ≤ 1) (hmlo : η * U.card ≤ 2 * (l : ℝ))
    (hF : ∀ D ∈ F, D ⊆ U ∧ δ * U.card ≤ D.card)
    (hloss : F.card * Real.exp (-(δ ^ 2 * (2 * l)) / 16) < 1 / 2)
    (hhalf : F.card * Real.exp (-((δ / 2) ^ 2 * l) / 16) < 1 / 2) :
    let B : ℝ := 4 * (2 * b + 20 * U.card / (η * Real.sqrt U.card))
    ∃ L ⊆ U, ∃ H ⊆ U, ∃ Y ⊆ U, L.card = s ∧ H.card = s ∧ (Y.card = l ∨ Y.card = 2 * l) ∧
      Disjoint L H ∧ Disjoint L Y ∧ Disjoint H Y ∧ (∀ D ∈ F, δ * l / 4 ≤ ((Y ∩ D).card : ℝ)) ∧
      α / 4 * ((s : ℝ) ^ 2 / B - s) ≤
        (E H + α * entries G.Adj H Y) - (E L + α * entries G.Adj L Y) := by
  classical
  let B : ℝ := 4 * (2 * b + 20 * U.card / (η * Real.sqrt U.card))
  have hn : (0 : ℝ) < U.card := Nat.cast_pos.mpr (by omega)
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨R, hR, hcap, W, hWU, hcW, hw⟩ := exists_collision_controlled_sample G U F hr hq hd hη
    heta (m := 2 * l) (by omega) (by omega) (by exact_mod_cast hmlo) hδ hF (by simpa using hloss)
  obtain ⟨hRU, hRc⟩ := mem_powersetCard.mp hR
  let S := W \ R
  let f v := (R.filter (G.Adj v)).card
  have hSU : S ⊆ U := sdiff_subset.trans hWU
  have hS : 3 * s ≤ S.card := by have he := le_card_sdiff R W; dsimp only [S]; omega
  have hmul (v : V) (hv : v ∈ S) : ((S.filter fun u => f u = f v).card : ℝ) ≤ B := by
    apply le_trans _ (hw v (mem_sdiff.mp hv).1).le
    apply Nat.cast_le.mpr (card_le_card ?_)
    intro u hu
    obtain ⟨huS, he⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hSU huS, he.symm⟩
  obtain ⟨L,hLS,H,hHS,hLc,hHc,hLH,_,hgap⟩ := degree_quantiles S f hs hS hB.le hmul
  let w v : ℝ := α * (((H.filter (G.Adj v)).card : ℝ) - (L.filter (G.Adj v)).card)
  have hweight (Y : Finset V) : ∑ v ∈ Y, w v =
      α * ((entries G.Adj H Y : ℝ) - entries G.Adj L Y) := by
    dsimp only [w]
    rw [← mul_sum, sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
      entries_swap G.Adj (fun ⦃_ _⦄ h => G.adj_symm h) H Y,
      entries_swap G.Adj (fun ⦃_ _⦄ h => G.adj_symm h) L Y, entries_eq_sum, entries_eq_sum]
  have hsep : α / 4 * ((s : ℝ) ^ 2 / B - s) ≤ (∑ v ∈ R, w v) / 4 := by
    rw [hweight]
    have hg := (div_le_iff₀ hB).mpr (show (s : ℝ) ^ 2 ≤
      ((∑ v ∈ H, (f v : ℝ)) - (∑ u ∈ L, (f u : ℝ)) + s) * B by rwa [mul_comm])
    simp only [← Nat.cast_sum, f, ← entries_eq_sum] at hg
    have hh : (s : ℝ)^2 / B - s ≤ (entries G.Adj H R : ℝ) - entries G.Adj L R := by
      linarith only [hg]
    linarith only [mul_le_mul_of_nonneg_left hh hα]
  let F' := F.image (fun D => R ∩ D)
  have htest (D : Finset V) (hD : D ∈ F') : D ⊆ R ∧ δ / 2 * R.card ≤ D.card := by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hD
    refine ⟨inter_subset_left, ?_⟩
    rw [hRc]
    linarith only [hcap A hA]
  have hgood := capture_majority R F' hl (by omega : l ≤ R.card)
    (show 0 ≤ δ / 2 by positivity) htest
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_image_le (s := F) (f := fun D => R ∩ D)))
      (Real.exp_pos _).le).trans_lt hhalf)
  let P (Y : Finset V) := ∀ A ∈ F', δ / 2 * l / 2 ≤ ((Y ∩ A).card : ℝ)
  have hLR : Disjoint L R := disjoint_sdiff_self_left.mono_left hLS
  have hHR : Disjoint H R := disjoint_sdiff_self_left.mono_left hHS
  dsimp only
  obtain hfull | ⟨Y, hY, hPY, hrev⟩ := full_or_reversed_half R w (E H - E L) hRc P hgood
  · refine ⟨L, hLS.trans hSU, H, hHS.trans hSU, R, hRU, hLc, hHc, Or.inr hRc, hLH, hLR, hHR,
      fun D hD => ?_, ?_⟩
    · have h := hcap D hD
      push_cast at h
      nlinarith only [h, mul_nonneg hδ (Nat.cast_nonneg (α := ℝ) l)]
    · have h := hsep.trans hfull
      rw [hweight] at h
      linarith only [h]
  · obtain ⟨hYR, hYc⟩ := mem_powersetCard.mp hY
    refine ⟨H, hHS.trans hSU, L, hLS.trans hSU, Y, hYR.trans hRU, hHc, hLc, Or.inl hYc,
      hLH.symm, hHR.mono_right hYR, hLR.mono_right hYR, fun D hD => ?_, ?_⟩
    · have h := hPY (R ∩ D) (mem_image.mpr ⟨D, hD, rfl⟩)
      rw [← inter_assoc, inter_eq_left.mpr hYR] at h
      linarith only [h]
    · have h := hsep.trans hrev
      rw [hweight] at h
      linarith only [h]

end MathlibExt.GraphTheory.RamseyInducedSizes
