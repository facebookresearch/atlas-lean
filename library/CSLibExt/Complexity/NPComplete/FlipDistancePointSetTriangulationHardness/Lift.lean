/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Regions

/-!
# Lifting the descending walk through a region substitution

An exchange in the core changes at most one surviving edge in each direction. Distinct
maximal graphs cannot be comparable, so either the full graphs agree or the change is
a single flip. The terminal core is independent of the choice of fillings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry Internal.Diameter

variable {I J : Instance} {G H : Graph I}

/-- At most one edge of the first graph is absent from the second. -/
def OneLoss {n : ℕ} (G H : SimpleGraph (Fin n)) :=
  ∀ ⦃e f⦄, e ∈ G.edgeSet → e ∉ H.edgeSet → f ∈ G.edgeSet → f ∉ H.edgeSet → e = f

/-- Two distinct triangulations losing at most one edge in either direction are adjacent. -/
theorem flip_of_losses (hg : IsTriangulation I G) (hh : IsTriangulation I H)
    (hne : G ≠ H) (h : OneLoss G H) (h' : OneLoss H G) : (flipGraph I).Adj G H := by
  have h₁ : ¬ G.edgeSet ⊆ H.edgeSet := fun ht =>
    hne (hg.eq_of_le hh.prop (SimpleGraph.edgeSet_subset_edgeSet.mp ht))
  have h₂ : ¬ H.edgeSet ⊆ G.edgeSet := fun ht =>
    hne (hh.eq_of_le hg.prop (SimpleGraph.edgeSet_subset_edgeSet.mp ht)).symm
  obtain ⟨u, hu, hu'⟩ := Set.not_subset.mp h₁
  obtain ⟨v, hv, hv'⟩ := Set.not_subset.mp h₂
  refine (SimpleGraph.fromRel_adj _ _ _).mpr
    ⟨hne, .inl ⟨hg, hh, u, hu, v, fun he => hv' (he.symm ▸ hu), ?_⟩⟩
  ext e
  constructor
  · intro he
    by_cases he' : e ∈ G.edgeSet
    · exact .inr ⟨he', fun heq => hu' ((show e = u from heq) ▸ he)⟩
    · exact .inl (h' he he' hv hv')
  · rintro (rfl | ⟨he, hn⟩)
    · exact hv
    · by_contra hno
      exact hn (h he hno hu hu')

namespace Partition

variable {ι : Type} {P : Partition I J ι} {F : Graph J}

private theorem expand_loss (P : Partition I J ι) (F : Graph J) (h : OneLoss G H) :
    OneLoss (P.expand F G) (P.expand F H) := by
  have project (e) (he : e ∈ (P.expand F G).edgeSet) (hn : e ∉ (P.expand F H).edgeSet) :
      ∃ u, u ∈ G.edgeSet ∧ u ∉ H.edgeSet ∧ P.embed.sym2Map u = e := by
    simp only [expand, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_sdiff,
      SimpleGraph.edgeSet_map, Set.mem_union, Set.mem_sdiff, Set.mem_image] at he hn
    rcases he with h | ⟨⟨u,hu,rfl⟩,hx⟩
    · exact (hn (.inl h)).elim
    · exact ⟨u, hu, fun h => hn (.inr ⟨⟨u,h,rfl⟩,hx⟩), rfl⟩
  intro e f he he' hf hf'
  obtain ⟨u, hu,hu',rfl⟩ := project e he he'
  obtain ⟨v, hv,hv',rfl⟩ := project f hf hf'
  exact congrArg P.embed.sym2Map (h hu hu' hv hv')

/-- A core walk of triangulations retaining the rim edges lifts through a fixed filling
to a walk no longer than the original, assuming both point sets are in general position. -/
theorem lift (gp : GeneralPosition (pts I)) (gq : GeneralPosition (pts J))
    (hf : P.Filling F) (w : (flipGraph I).Walk G H)
    (hs : ∀ T ∈ w.support, IsTriangulation I T ∧ P.rim ≤ T) :
    ∃ p : (flipGraph J).Walk (P.expand F G) (P.expand F H), p.length ≤ w.length := by
  induction w with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons A B C f w ih =>
    have tail : ∀ T ∈ w.support, IsTriangulation I T ∧ P.rim ≤ T :=
      fun T h => hs T (List.mem_cons_of_mem _ h)
    obtain ⟨p, hp⟩ := ih tail
    rw [SimpleGraph.Walk.length_cons]
    by_cases he : P.expand F A = P.expand F B
    · rw [he]
      exact ⟨p, hp.trans (Nat.le_succ _)⟩
    obtain ⟨ha, ra⟩ := hs A List.mem_cons_self
    obtain ⟨hb, rb⟩ := tail _ w.start_mem_support
    have hadj := flip_of_losses (triangulate gp gq hf ha ra) (triangulate gp gq hf hb rb) he
      (expand_loss _ _ fun {_ _} => lost_unique f)
      (expand_loss _ _ fun {_ _} => lost_unique f.symm)
    exact ⟨.cons hadj p, Nat.succ_le_succ hp⟩

/-- A generic strictly convex lifting of a core in general position with at least three
vertices and protected rims admits a common reflex-free destination from an initial
triangulation containing the rims. Every filling gives a walk to its expansion of that
destination in at most `n.choose 2` flips, for a full point set in general position. -/
theorem descend_expand (gp : GeneralPosition (pts I)) (gq : GeneralPosition (pts J))
    (hn : 3 ≤ I.1) {h : Fin I.1 → ℝ} (gen : GenericHeight (pts I) h)
    (sc : StrictlyConvexHeight (pts I) h) (pr : Protected I h P.rim)
    (hg : IsTriangulation I G) (hr : P.rim ≤ G) :
    ∃ H, IsTriangulation I H ∧ ReflexFree (pts I) h H ∧ P.rim ≤ H ∧
      ∀ F, P.Filling F → ∃ p : (flipGraph J).Walk (P.expand F G) (P.expand F H),
        p.length ≤ I.1.choose 2 := by
  obtain ⟨H, hh, rf, w, hw, hs⟩ := descend gp hn gen sc pr hg hr
  refine ⟨H, hh, rf, (hs _ w.end_mem_support).2, fun F hf => ?_⟩
  obtain ⟨p, hp⟩ := lift gp gq hf w hs
  exact ⟨p, hp.trans hw⟩

end Partition

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
