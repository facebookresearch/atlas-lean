/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Tactic.Choose

/-!
# Closed-ball coverings of bounded centers

The centers to be covered form a bounded set, but neither the radii nor the union of the
available balls need be bounded.
-/

open Metric Set

namespace ClosedCenters

private lemma layer_overlap {α : Type*} {Q : ℕ} (S : Fin Q → Set (Set α))
    (hd : ∀ i, (S i).PairwiseDisjoint id) (x : α) :
    {B ∈ ⋃ i, S i | x ∈ B}.Finite ∧ {B ∈ ⋃ i, S i | x ∈ B}.ncard ≤ Q := by
  rw [← encard_le_coe_iff_finite_ncard_le, ← inter_ofPred_eq_sep, iUnion_inter]
  refine (encard_iUnion_le_of_fintype _).trans ?_
  calc
    _ ≤ ∑ _i : Fin Q, (1 : ENat) := by
      refine Finset.sum_le_sum fun i _ => encard_le_one_iff_subsingleton.mpr ?_
      intro B hB C hC
      exact (hd i).elim_set hB.1 hC.1 x hB.2 hC.2
    _ = Q := by simp

/-- **Besicovitch covering of a bounded set of centers.** In Euclidean dimension `n ≥ 1`
there are positive integers `P` and `Q` depending only on the dimension. Let `A` be bounded
and `F` a family of closed balls of positive radius with a ball centered at each point of `A`.
A countable subfamily covers `A` with at most `P` members through any point of the ambient
space. Also, at most `Q` countable subfamilies together cover `A`, with distinct closed balls
disjoint within each subfamily. Empty layers are allowed. All balls keep their original radii.

This version uses `Besicovitch.exist_disjoint_covering_families` with
`Besicovitch.one_lt_goodτ` and `Besicovitch.isEmpty_satelliteConfig_multiplicity`. Unlike the
indexed theorem, it requires no bound on the radii and includes countability and finite overlap.
Countability uses `Set.PairwiseDisjoint.countable_of_nonempty_interior`. The dimension
restriction matches the stated setting but is not needed for the argument, which also works
in dimension zero.

Source: [J. Kinnunen, *Real Analysis*, Aalto University, 2 April 2026 (§4.1, Theorem 4.2(1–2),
p. 87 and interpretation, p. 88; the volume proof on pp. 90–93 uses Lemma 4.5,
pp. 89–90)][kinnunen2026real] (not read; unverified). -/
public theorem cover (n : ℕ) (_hn : 1 ≤ n) :
    ∃ P Q : ℕ, 0 < P ∧ 0 < Q ∧ ∀ A : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded A →
    ∀ F : Set (Set (EuclideanSpace ℝ (Fin n))),
      (∀ B ∈ F, ∃ x r, 0 < r ∧ B = closedBall x r) →
      (∀ x ∈ A, ∃ r, 0 < r ∧ closedBall x r ∈ F) →
      (∃ G ⊆ F, G.Countable ∧ A ⊆ ⋃₀ G ∧
        ∀ x, {B ∈ G | x ∈ B}.Finite ∧ {B ∈ G | x ∈ B}.ncard ≤ P) ∧
      (∃ S : Fin Q → Set (Set (EuclideanSpace ℝ (Fin n))),
        (∀ i, S i ⊆ F ∧ (S i).Countable ∧ (S i).PairwiseDisjoint id) ∧
        A ⊆ ⋃ i, ⋃₀ S i) := by
  let E := EuclideanSpace ℝ (Fin n)
  let N := Besicovitch.multiplicity E
  have hN : 0 < N := by
    exact lt_of_lt_of_le (by simp : 0 < ({0} : Finset E).card)
      (Besicovitch.card_le_multiplicity (by simp) (by simp))
  refine ⟨N, N, hN, hN, ?_⟩
  intro A hA F hF centers
  suffices layers : ∃ S : Fin N → Set (Set E),
      (∀ i, S i ⊆ F ∧ (S i).PairwiseDisjoint id) ∧ A ⊆ ⋃ i, ⋃₀ S i by
    obtain ⟨S, hS, hcov⟩ := layers
    have count (i) : (S i).Countable := by
      apply (hS i).2.countable_of_nonempty_interior
      intro B hB
      obtain ⟨x, r, hr, rfl⟩ := hF _ ((hS i).1 hB)
      exact ⟨x, ball_subset_interior_closedBall (mem_ball_self hr)⟩
    exact ⟨⟨⋃ i, S i, iUnion_subset fun i => (hS i).1, countable_iUnion count,
        by rwa [sUnion_iUnion], layer_overlap S fun i => (hS i).2⟩,
      S, fun i => ⟨(hS i).1, count i, (hS i).2⟩, hcov⟩
  choose r hpos hr using fun x : A => centers x x.2
  let B (x : A) := closedBall x.val (r x)
  -- A radius larger than the diameter gives a cover without shrinking any ball.
  by_cases big : ∃ x : A, diam A < r x
  · obtain ⟨x, hx⟩ := big
    refine ⟨fun _ => {B x}, fun _ => ⟨singleton_subset_iff.mpr (hr x),
      pairwiseDisjoint_singleton _ _⟩, ?_⟩
    intro y hy
    exact mem_iUnion.mpr ⟨⟨0, hN⟩, mem_sUnion.mpr ⟨B x, rfl,
      (dist_le_diam_of_mem hA hy x.2).trans hx.le⟩⟩
  have hsmall (x : A) : r x ≤ diam A := le_of_not_gt fun h => big ⟨x, h⟩
  let pkg : Besicovitch.BallPackage A E := ⟨Subtype.val, r, hpos, diam A, hsmall⟩
  obtain ⟨s, hd, hcover⟩ := Besicovitch.exist_disjoint_covering_families
    (Besicovitch.one_lt_goodτ E) (Besicovitch.isEmpty_satelliteConfig_multiplicity E) pkg
  refine ⟨fun i => B '' s i, fun i => ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact hr x
  · exact Set.Pairwise.image (f := B) (r := Disjoint) (hd i)
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (show y ∈ range pkg.c from ⟨⟨y, hy⟩, rfl⟩))
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hi
    exact mem_iUnion.mpr ⟨i, mem_sUnion.mpr ⟨B x, mem_image_of_mem B hx,
      ball_subset_closedBall hyx⟩⟩

end ClosedCenters
