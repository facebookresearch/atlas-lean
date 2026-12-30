/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.AugmentEdges
public import MathlibExt.GraphTheory.RamseyInducedSizes.SeparatedWindows
public import MathlibExt.GraphTheory.RamseyInducedSizes.CollisionSupport
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Distinct induced edge totals after augmenting with petals

The image contains only subgraphs formed by the prescribed number of petals and satisfying the
reservoir-edge balance test. Internal petal edges are accounted for before counting distinct
values, including when the number of petals is one.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

open Classical in
/-- Edge totals on `W ∪ U` augmented by `z` petals of `M`, using only augmentations whose
ordered edge count from their union into `U` is within `B` of `t`. -/
@[expose] public noncomputable def augmentationValues {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (W U : Finset (Fin n)) (M : Finset (Finset (Fin n))) (z : ℕ) (t B : ℝ) :
    Finset ℕ :=
  ((M.powersetCard z).filter fun Z => |(entries G.Adj (Z.biUnion id) U : ℝ) - t| ≤ B).image
    (fun Z => edgesIn G (W ∪ U ∪ Z.biUnion id))

/-- For a fixed family `T` of `z-1` petals and disjoint candidate family `X` in `M`, the image
of the augmented edge counts lies in the balanced augmentation set if every insertion passes
the balance test. -/
public theorem augmentation_row_subset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W U : Finset (Fin n)) (M T X : Finset (Finset (Fin n))) (z : ℕ) (t B : ℝ)
    (hT : T ⊆ M) (hc : T.card + 1 = z) (hX : X ⊆ M) (hXT : Disjoint X T)
    (hbal : ∀ x ∈ X, |(entries G.Adj ((insert x T).biUnion id) U : ℝ) - t| ≤ B) :
    X.image (fun x => edgesIn G ((W ∪ U ∪ T.biUnion id) ∪ x)) ⊆
      augmentationValues G W U M z t B := by
  classical
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨insert x T, mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨insert_subset (hX hx) hT, by rw [card_insert_of_notMem (disjoint_left.mp hXT hx), hc]⟩,
    hbal x hx⟩, ?_⟩
  simp only [biUnion_insert, id_eq, union_assoc, union_comm x (T.biUnion id)]

/-- Counts balanced edge totals along a switching walk. Every good index `i` supplies at least
`b` distinct augmented labels lying within `r` of a common translate of its base edge count.
Each label is realized by adding one candidate petal to its `z - 1` base petals. Removing up to
`D` bad indices and charging oversized jumps leaves a budget for `L` separated base values.
Then `b L σ ≤ (2r + σ)` times the number of distinct balanced augmentation values. -/
public theorem augmentation_from_windows {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W U : Finset (Fin n)) (M : Finset (Finset (Fin n))) (τ z : ℕ) (t B : ℝ)
    (T X : ℕ → Finset (Finset (Fin n))) (good : Finset ℕ) (a : ℝ) {σ ρ r b L D : ℝ}
    (hσ : 0 < σ) (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hT : ∀ i ∈ good, T i ⊆ M ∧ (T i).card + 1 = z ∧ X i ⊆ M ∧ Disjoint (X i) (T i))
    (hbal : ∀ i ∈ good, ∀ x ∈ X i, |(entries G.Adj ((insert x (T i)).biUnion id) U : ℝ) - t| ≤ B)
    (hlen : (((range (τ + 1)) \ good).card : ℝ) ≤ D)
    (hdata : let base i := W ∪ U ∪ (T i).biUnion id
      let p i : ℝ := edgesIn G (base i)
      let label i x := edgesIn G (base i ∪ x)
      p 0 + σ ≤ p τ ∧ L * (ρ + σ) + D * (ρ + σ) +
        (∑ i ∈ range τ, if ρ < p (i + 1) - p i then p (i + 1) - p i else 0) ≤ p τ - p 0 ∧
      ∀ i ∈ good, b ≤ ((X i).image (label i)).card ∧ ∀ x ∈ X i, |(label i x : ℝ) - (p i + a)| ≤ r) :
    b * L * σ ≤ (augmentationValues G W U M z t B).card * (2 * r + σ) := by
  classical
  obtain ⟨hspan,hbudget,hrow⟩ := hdata
  let base i := W ∪ U ∪ (T i).biUnion id
  let label i x := edgesIn G (base i ∪ x)
  apply switch_window_yield (augmentationValues G W U M z t B) τ good
    (fun i => (X i).image (label i)) Nat.cast (fun i => (edgesIn G (base i) : ℝ)) a hr hρ hσ hb
    hspan hlen hbudget
  · intro i hi
    obtain ⟨ht,hs,hx,hd⟩ := hT i hi
    exact augmentation_row_subset G W U M (T i) (X i) z t B ht hs hx hd (hbal i hi)
  · exact fun i hi => (hrow i hi).1
  · intro i hi y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (hrow i hi).2 x hx

/-- For disjoint candidates with one common internal edge count, collisions of augmented edge
counts are exactly collisions of the cross-degrees. Hence a surviving subfamily's squared size
is bounded by its number of augmented totals times the original ordered collision budget. -/
public theorem augmented_row_support {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) {T X : Finset (Finset (Fin n))} (hTX : T ⊆ X) {e : ℕ}
    (hX : ∀ x ∈ X, Disjoint A x ∧ edgesIn G x = e) :
    T.card ^ 2 ≤ (T.image (fun x => edgesIn G (A ∪ x))).card *
      (X.card + (offCollisions X (entries G.Adj A)).card) := by
  classical
  have h := support_from_collisions (fun x => edgesIn G (A ∪ x)) hTX
  have he : offCollisions X (fun x => edgesIn G (A ∪ x)) = offCollisions X (entries G.Adj A) := by
    apply filter_congr
    intro p hp
    obtain ⟨hu,hv,_⟩ := mem_offDiag.mp hp
    dsimp only
    rw [edgesIn_union G A p.1 (hX _ hu).1, edgesIn_union G A p.2 (hX _ hv).1,
      (hX _ hu).2, (hX _ hv).2]
    omega
  rwa [he] at h

end MathlibExt.GraphTheory.RamseyInducedSizes
