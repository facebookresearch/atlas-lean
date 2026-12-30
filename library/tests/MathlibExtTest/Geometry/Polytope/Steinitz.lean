/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum
import MathlibExt.Geometry.Polytope.Steinitz

/-! # Tests for Steinitz's theorem -/

open MathlibExt.Geometry.Polytope

namespace MathlibExtTest.Geometry.Polytope.Steinitz

/-- The drawing of `K₄` with one vertex inside the triangle of the others. -/
private theorem k4_isPlanar : (⊤ : SimpleGraph (Fin 4)).IsPlanar := by
  let f : Fin 4 → ℝ × ℝ := ![(0, 2), (-2, -1), (2, -1), (0, 0)]
  have hinj : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [f] at h
  have comm : ∀ p q, SimpleGraph.Segment p q ⊆ SimpleGraph.Segment q p := by
    rintro p q z ⟨t, h0, h1, hx, hy⟩
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩
  have key : ∀ a b c d : Fin 4, a < b → c < d → (a ≠ c ∨ b ≠ d) →
      SimpleGraph.Segment (f a) (f b) ∩ SimpleGraph.Segment (f c) (f d) ⊆
        {f a, f b} ∩ {f c, f d} := by
    rintro a b c d hab hcd hne ⟨x, y⟩ ⟨⟨s, hs, hs', hx, hy⟩, t, ht, ht', hx', hy'⟩
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | (fin_cases c <;> fin_cases d <;> first
          | exact absurd hcd (by decide)
          | exact absurd hne (by decide)
          | (simp [f] at hx hy hx' hy' ⊢; grind))
  refine Or.inr ⟨f, hinj, fun a b h => hinj.ne h.ne, fun a b c d hab hcd hne => ?_⟩
  rcases lt_or_gt_of_ne hab.ne with h | h <;> rcases lt_or_gt_of_ne hcd.ne with h' | h'
  · exact key a b c d h h' (by grind)
  · rw [Set.pair_comm (f c)]
    exact (Set.inter_subset_inter_right _ (comm _ _)).trans (key a b d c h h' (by grind))
  · rw [Set.pair_comm (f a)]
    exact (Set.inter_subset_inter_left _ (comm _ _)).trans (key b a c d h h' (by grind))
  · rw [Set.pair_comm (f a), Set.pair_comm (f c)]
    exact (Set.inter_subset_inter (comm _ _) (comm _ _)).trans (key b a d c h h' (by grind))

/-- The complete graph `K₄` is the graph of a 3-polytope, such as a tetrahedron. -/
example : ∃ s : Finset (EuclideanSpace ℝ (Fin 3)),
    (interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty ∧
      Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g graph s) := by
  refine (GraphWanted.steinitz _).1 ⟨k4_isPlanar, by simp, fun S hS => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h] at hS
    simp at hS
  have : Nonempty ((S : Set (Fin 4))ᶜ : Set (Fin 4)) := ⟨⟨v, by simpa using hv⟩⟩
  exact ⟨fun a b => by
    by_cases h : a = b
    · exact h ▸ .refl _
    · exact SimpleGraph.Adj.reachable fun h' => h (Subtype.ext h')⟩

/-- Connectivity cannot be dropped: `K₃` is planar, but no 3-polytope has only three vertices. -/
example : ¬ ∃ s : Finset (EuclideanSpace ℝ (Fin 3)),
    (interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty ∧
      Nonempty ((⊤ : SimpleGraph (Fin 3)) ≃g graph s) := by
  intro h
  simpa using ((GraphWanted.steinitz _).2 h).2.card_gt

/-- Planarity cannot be dropped: `K₅` is not the graph of a 3-polytope. -/
example : ¬ ∃ s : Finset (EuclideanSpace ℝ (Fin 3)),
    (interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty ∧
      Nonempty ((⊤ : SimpleGraph (Fin 5)) ≃g graph s) := by
  intro h
  have h5 := (((GraphWanted.steinitz _).2 h).1.degree_sum_bounds _ (by simp)).1
  simp at h5

/-- The graph of every 3-polytope is planar. -/
example (s : Finset (EuclideanSpace ℝ (Fin 3)))
    (hs : (interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty) :
    (graph s).IsPlanar := by
  let := (extremePoints_finite s).fintype
  exact ((GraphWanted.steinitz (graph s)).2 ⟨s, hs, ⟨.refl⟩⟩).1

end MathlibExtTest.Geometry.Polytope.Steinitz
