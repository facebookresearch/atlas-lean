/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.AugmentEdges
public import MathlibExt.GraphTheory.RamseyInducedSizes.PetalCollision
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Edge accounting for one augmentation switch

The score difference for a pair of petals has a deterministic offset and a linear sample term
on the deleted reservoir vertices. At a half exposure its mean also records the gap between
the two full first-exposure degrees.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem entries_union_right {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x A B : Finset (Fin n)) (h : Disjoint A B) :
    entries G.Adj x (A ∪ B) = entries G.Adj x A + entries G.Adj x B := by
  have hs ⦃u v⦄ : G.Adj u v → G.Adj v u := G.adj_symm
  rw [entries_swap G.Adj hs x (A ∪ B), entries_union_left G.Adj h,
    entries_swap G.Adj hs A x, entries_swap G.Adj hs B x]

/-- A petal's edges into three disjoint sets `W,U,C`, after deleting `D ⊆ U`, equal its
original total into the three sets minus its edges into `D`. -/
public theorem petal_after_deletion {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x W U C D : Finset (Fin n)) (hD : D ⊆ U) (hWU : Disjoint W U) (hWC : Disjoint W C)
    (hUC : Disjoint U C) :
    (entries G.Adj x (W ∪ (U \ D) ∪ C) : ℤ) = entries G.Adj x W + entries G.Adj x U +
      entries G.Adj x C - entries G.Adj x D := by
  have h := entries_union_right G x (U \ D) D disjoint_sdiff_self_left
  rw [sdiff_union_of_subset hD] at h
  rw [entries_union_right G _ _ _ (disjoint_union_left.mpr ⟨hWC, hUC.mono_left sdiff_subset⟩),
    entries_union_right G _ _ _ (hWU.mono_right sdiff_subset)]
  omega

/-- The deterministic part of a petal's edge increment before deleting reservoir vertices;
`C` is the union of those switching petals which are kept. -/
@[expose] public noncomputable def petalOffset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (W U C x : Finset (Fin n)) : ℤ :=
  (edgesIn G x : ℤ) + entries G.Adj x W + entries G.Adj x U + entries G.Adj x C

/-- Replacing petal `y` by `x` outside the disjoint background sets `W,U,C` changes the induced
edge count by the difference of the petal offsets minus their multiplicity difference summed
over `D ⊆ U`. -/
public theorem swap_edge_difference {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W U C x y D : Finset (Fin n)) (hD : D ⊆ U) (hWU : Disjoint W U) (hWC : Disjoint W C)
    (hUC : Disjoint U C) (hx : Disjoint x (W ∪ U ∪ C)) (hy : Disjoint y (W ∪ U ∪ C)) :
    let A := W ∪ (U \ D) ∪ C
    (edgesIn G (A ∪ x) : ℤ) - edgesIn G (A ∪ y) =
      petalOffset G W U C x - petalOffset G W U C y - ∑ v ∈ D, petalWeight G x y v := by
  intro A
  have hA : A ⊆ W ∪ U ∪ C :=
    union_subset_union (union_subset_union Subset.rfl sdiff_subset) Subset.rfl
  rw [edgesIn_union G A x (hx.symm.mono_left hA), edgesIn_union G A y (hy.symm.mono_left hA),
    entries_swap G.Adj (fun ⦃_ _⦄ h => G.adj_symm h) A x,
    entries_swap G.Adj (fun ⦃_ _⦄ h => G.adj_symm h) A y, sum_petalWeight]
  push_cast
  dsimp only [A,petalOffset]
  rw [petal_after_deletion G x W U C D hD hWU hWC hUC,
    petal_after_deletion G y W U C D hD hWU hWC hUC]
  ring

/-- For equal internal and reservoir edge counts, the mean gap of a switch when deleting half
of `R` is at least half the high-minus-low degree gap on `R` minus the degree variation on `W`
and the possible cross edges to the retained switching vertices `C`. -/
public theorem half_swap_drift {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W U C x y R : Finset (Fin n)) {k : ℕ} (hy : y.card ≤ k)
    (hE : edgesIn G x = edgesIn G y) (hU : entries G.Adj x U = entries G.Adj y U)
    {ε g : ℝ} (hW : (entries G.Adj y W : ℝ) - entries G.Adj x W ≤ ε)
    (hgap : g ≤ (entries G.Adj y R : ℝ) - entries G.Adj x R) :
    g / 2 - ε - k * (C.card : ℝ) ≤ (petalOffset G W U C x - petalOffset G W U C y : ℤ) -
      (∑ v ∈ R, (petalWeight G x y v : ℝ)) / 2 := by
  have hc : (entries G.Adj y C : ℝ) ≤ k * (C.card : ℝ) := by
    exact_mod_cast (Rel.card_interedges_le_mul G.Adj y C).trans (Nat.mul_le_mul_right C.card hy)
  rw [← Int.cast_sum, sum_petalWeight]
  dsimp only [petalOffset]
  rw [hE, hU]
  push_cast
  linarith only [hc, hW, hgap, Nat.cast_nonneg (α := ℝ) (entries G.Adj x C)]

end MathlibExt.GraphTheory.RamseyInducedSizes
