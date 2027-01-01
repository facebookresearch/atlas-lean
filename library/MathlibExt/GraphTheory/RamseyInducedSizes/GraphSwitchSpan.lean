/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.SwapScores
public import MathlibExt.GraphTheory.RamseyInducedSizes.QuadraticFlags
import MathlibExt.GraphTheory.RamseyInducedSizes.HalfSamples
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Endpoint rise and oversized jumps for the actual induced-edge walk

For each step, the old and new vertex sets differ by replacing one high petal by a low petal.
The identities are first proved for every possible deletion, then averaged over a common half
of the reservoir. No independence of the successive switches is assumed.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- A switch with common background `C`, entering petal `x` and departing petal `y` has
deterministic offset `a` and coefficient `w` for each deleted vertex. -/
@[expose] public noncomputable def switchOffset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (W U C x y : Finset (Fin n)) : ℝ :=
  (petalOffset G W U C x - petalOffset G W U C y : ℤ)

/-- For a path replacing `y i` by `x i` outside the common remainder `C i`, the total increment
of the induced edge counts equals a single affine statistic on the deleted reservoir subset.
Here `V i` is the union of switching petals at index `i`, `W,U,V i` are the three background
parts, and all adjacency involving an entering or departing petal is counted. -/
public theorem graph_span_affine {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W U D : Finset (Fin n)) (V C x y : ℕ → Finset (Fin n)) (s : ℕ) (hD : D ⊆ U)
    (hWU : Disjoint W U) (hs : ∀ i < s, Disjoint W (C i) ∧ Disjoint U (C i) ∧
      Disjoint (x i) (W ∪ U ∪ C i) ∧ Disjoint (y i) (W ∪ U ∪ C i) ∧
      V i = C i ∪ y i ∧ V (i + 1) = C i ∪ x i) :
    let height i : ℝ := edgesIn G (W ∪ (U \ D) ∪ V i)
    let a i := switchOffset G W U (C i) (x i) (y i)
    let w i v := -(petalWeight G (x i) (y i) v : ℝ)
    height s - height 0 = (∑ i ∈ range s, a i) + ∑ v ∈ D, ∑ i ∈ range s, w i v := by
  intro height a w
  rw [← sum_range_sub height s, sum_comm (s := D), ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hWC,hUC,hx,hy,hV,hV'⟩ := hs i (mem_range.mp hi)
  have h := congrArg (Int.cast : ℤ → ℝ) (swap_edge_difference G W U (C i) (x i) (y i) D
    hD hWU hWC hUC hx hy)
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_sum] at h
  dsimp only [height, a, w, switchOffset]
  rw [hV',hV, ← union_assoc (W ∪ (U \ D)), ← union_assoc (W ∪ (U \ D)), sum_neg_distrib]
  rw [Int.cast_sub]
  exact h

/-- If the first-exposure gap on `R` between the departing and entering petals of every swap
is at least `t`, population degrees and internal edge counts agree within each pair, `W`-degree
loss is at most `ε`, and the possible cross-edge loss to the common remainder is at most `E`,
then on at least half the reservoir half samples the actual edge-count rise is at least
`s * (t / 2 - ε - E)`. -/
public theorem graph_half_endpoint {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W U R : Finset (Fin n)) (V C x y : ℕ → Finset (Fin n)) (s : ℕ) {m k : ℕ}
    (hR : R.card = 2 * m) (hRU : R ⊆ U) (hWU : Disjoint W U) {t ε E : ℝ}
    (hpath : ∀ i < s, Disjoint W (C i) ∧ Disjoint U (C i) ∧
      Disjoint (x i) (W ∪ U ∪ C i) ∧ Disjoint (y i) (W ∪ U ∪ C i) ∧
      V i = C i ∪ y i ∧ V (i + 1) = C i ∪ x i)
    (hgeom : ∀ i < s, (y i).card ≤ k ∧ edgesIn G (x i) = edgesIn G (y i) ∧
      entries G.Adj (x i) U = entries G.Adj (y i) U ∧
      (entries G.Adj (y i) W : ℝ) - entries G.Adj (x i) W ≤ ε ∧
      t ≤ (entries G.Adj (y i) R : ℝ) - entries G.Adj (x i) R ∧ k * ((C i).card : ℝ) ≤ E) :
    (R.powersetCard m).card ≤ 2 * ((R.powersetCard m).filter fun D =>
      s * (t / 2 - ε - E) ≤ (edgesIn G (W ∪ (U \ D) ∪ V s) : ℝ) -
        edgesIn G (W ∪ (U \ D) ∪ V 0)).card := by
  let a i := switchOffset G W U (C i) (x i) (y i)
  let w i v := -(petalWeight G (x i) (y i) v : ℝ)
  have hrow (i : ℕ) (hi : i ∈ range s) : t / 2 - ε - E ≤ a i + (∑ v ∈ R, w i v) / 2 := by
    obtain ⟨hk,hE,hU,hW,hgap,hC⟩ := hgeom i (mem_range.mp hi)
    have h := half_swap_drift G W U (C i) (x i) (y i) R hk hE hU hW hgap
    dsimp only [a,w,switchOffset]
    rw [sum_neg_distrib]
    linarith only [h,hC]
  have htot : s * (t / 2 - ε - E) ≤ (∑ i ∈ range s, a i) +
      (∑ v ∈ R, ∑ i ∈ range s, w i v) / 2 := by
    have h := sum_le_sum hrow
    simp only [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, div_eq_mul_inv,
      ← sum_mul] at h ⊢
    rwa [sum_comm (t := R)] at h
  have hhalf := half_span_count R (fun v => ∑ i ∈ range s, w i v) _ _ hR htot
  apply hhalf.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro D hD
  obtain ⟨hp, hd⟩ := mem_filter.mp hD
  refine mem_filter.mpr ⟨hp, ?_⟩
  rw [graph_span_affine G W U D V C x y s ((mem_powersetCard.mp hp).1.trans hRU) hWU hpath]
  exact hd

end MathlibExt.GraphTheory.RamseyInducedSizes
