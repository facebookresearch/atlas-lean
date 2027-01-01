/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Blank

/-!
# Moving the pivot along a chain of triangles

Start with a fan from `p` and an extra empty triangle at `h`. Replace the first `m`
spokes by spokes from `h`, leaving the last spoke in place. The exact edge-set formula
will allow two different traversals to end at the same graph.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry

variable {m : ℕ} {I : Instance} {G H : Graph I} {p h : Fin I.1} {v : Fin (m + 1) → Fin I.1}

/-- Geometry of one traversal. The old pivot `p` and new pivot `h` are distinct from
the chain. Every consecutive triangle at `p` is empty and allows the next exchange. -/
structure Leg (I : Instance) (v : Fin (m + 1) → Fin I.1) (p h : Fin I.1) : Prop where
  inj : Function.Injective v
  diff : p ≠ h
  off : ∀ i, p ≠ v i
  free : ∀ i, h ≠ v i
  empty : ∀ i : Fin m, Blank (pts I) p (v i.castSucc) (v i.succ)
  cross : ∀ i : Fin m, Crosses (pts I) p (v i.castSucc) h (v i.succ)

namespace Leg

/-- Exactly the edges through stage `i`: the new spokes up to and including `i`, and
all original edges except the old spokes strictly before `i`. -/
def Stage (G H : Graph I) (p h : Fin I.1) (v : Fin (m + 1) → Fin I.1) (i : Fin (m + 1)) :=
  ∀ z, z ∈ H.edgeSet ↔ (∃ j ≤ i, z = s(h, v j)) ∨
    (z ∈ G.edgeSet ∧ ∀ j < i, z ≠ s(p, v j))

variable (L : Leg I v p h)

include L in
private theorem update {i : Fin m} {K : Graph I}
    (hs : Stage G H p h v i.castSucc)
    (he : K.edgeSet = insert s(h, v i.succ) (H.edgeSet \ {s(p, v i.castSucc)})) :
    Stage G K p h v i.succ := by
  intro z
  rw [he,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff,hs]
  constructor
  · rintro (rfl | ⟨h',hn⟩)
    · exact .inl ⟨_,le_rfl,rfl⟩
    rcases h' with ⟨k,hk,rfl⟩ | ⟨hg,hg'⟩
    · exact .inl ⟨k,hk.trans Fin.castSucc_lt_succ.le,rfl⟩
    · refine .inr ⟨hg,fun j hj => ?_⟩
      rcases lt_or_eq_of_le (show j ≤ i.castSucc from Nat.le_of_lt_succ hj) with hlt | rfl
      · exact hg' _ hlt
      · exact hn
  · rintro (⟨k,hk,rfl⟩ | ⟨hg,hn⟩)
    · by_cases h : k = i.succ
      · exact .inl (by rw [h])
      have hl : k < i.succ := lt_of_le_of_ne hk h
      refine .inr ⟨.inl ⟨k,Nat.le_of_lt_succ hl,rfl⟩,?_⟩
      intro he
      exact (Sym2.eq_iff.mp he).elim (fun h => L.diff h.1.symm) (fun h => L.free _ h.1)
    · exact .inr ⟨.inr ⟨hg,fun j hj => hn _ (hj.trans Fin.castSucc_lt_succ)⟩,
        hn _ Fin.castSucc_lt_succ⟩

include L in
private theorem sweep (gp : GeneralPosition (pts I)) (hg : IsTriangulation I G)
    (hp : G.Adj p h) (hh : G.Adj h (v 0)) (he : Blank (pts I) p (v 0) h)
    (hv : ∀ i, G.Adj p (v i)) (hr : ∀ i : Fin m, G.Adj (v i.castSucc) (v i.succ))
    (i : Fin (m + 1)) : ∃ H, IsTriangulation I H ∧ Moves I G H i.val ∧
      Blank (pts I) p (v i) h ∧ Stage G H p h v i := by
  induction i using Fin.induction with
  | zero =>
    refine ⟨G,hg,⟨.nil,le_rfl⟩,he,?_⟩
    intro z
    constructor
    · exact fun hz => .inr ⟨hz,by intro j hj; exact (hj.not_ge (Fin.zero_le _)).elim⟩
    · rintro (⟨j,hj,rfl⟩ | ⟨hz,_⟩)
      · rw [le_antisymm hj (Fin.zero_le _)]
        exact hh
      · exact hz
  | succ i ih =>
    obtain ⟨H,hH,⟨w,hw⟩,hb,hs⟩ := ih
    have spoke (k) (hk : i.castSucc ≤ k) : H.Adj p (v k) := by
      apply H.mem_edgeSet.mp
      refine (hs _).mpr (.inr ⟨hv k,fun j hj he => ?_⟩)
      rcases Sym2.eq_iff.mp he with ⟨_,h⟩ | ⟨h,_⟩
      · exact (hj.trans_le hk).ne (L.inj h.symm)
      · exact L.off _ h
    have h₁ : H.Adj p h := by
      apply H.mem_edgeSet.mp
      refine (hs _).mpr (.inr ⟨hp,fun j _ he => ?_⟩)
      exact (Sym2.eq_iff.mp he).elim (fun h => L.free _ h.2) (fun h => L.off _ h.1)
    have h₂ : H.Adj h (v i.castSucc) := H.mem_edgeSet.mp ((hs _).mpr (.inl ⟨_,le_rfl,rfl⟩))
    have h₃ : H.Adj (v i.castSucc) (v i.succ) := by
      apply H.mem_edgeSet.mp
      refine (hs _).mpr (.inr ⟨hr i,fun _ _ he => ?_⟩)
      exact (Sym2.eq_iff.mp he).elim (fun h => L.off _ h.1.symm) (fun h => L.off _ h.2.symm)
    obtain ⟨K,hk,hb',he'⟩ := pivot gp hH (spoke _ le_rfl) h₁ h₂.symm
      (spoke _ Fin.castSucc_lt_succ.le) h₃ hb (L.empty i) (L.cross i)
    refine ⟨K,(triangulations hk).2,⟨w.concat hk,?_⟩,hb'.last,L.update hs he'⟩
    rw [SimpleGraph.Walk.length_concat]
    exact Nat.succ_le_succ hw

include L in
/-- Traverse a leg of `m` intervals starting with the additional empty triangle at
`h`, in a triangulation in general position containing all indicated edges. At most `m`
flips give the final edge set and leave the additional triangle at the other end. -/
theorem traverse (gp : GeneralPosition (pts I)) (hg : IsTriangulation I G)
    (hp : G.Adj p h) (hh : G.Adj h (v 0)) (he : Blank (pts I) p (v 0) h)
    (hv : ∀ i, G.Adj p (v i)) (hr : ∀ i : Fin m, G.Adj (v i.castSucc) (v i.succ)) :
    ∃ H, IsTriangulation I H ∧ Moves I G H m ∧ Blank (pts I) p (v (Fin.last m)) h ∧
      ∀ z, z ∈ H.edgeSet ↔ (∃ j, z = s(h, v j)) ∨
        (z ∈ G.edgeSet ∧ ∀ j, j ≠ Fin.last m → z ≠ s(p, v j)) := by
  obtain ⟨H,ht,hm,hb,hs⟩ := L.sweep gp hg hp hh he hv hr (Fin.last m)
  refine ⟨H,ht,hm,hb,?_⟩
  simpa only [Stage,Fin.le_last, true_and, Fin.lt_last_iff_ne_last] using hs

end Leg

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
