/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Switch

/-!
# The two consecutive legs of an extreme bridge path

Write `v` for the first row visited and `w` for the second, each indexed starting at
the exposed end. The old pivots are the first point of `w` and the last point of `v`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry

variable {I : Instance} {m : ℕ} {v w : Fin (m + 1) → Fin I.1} {h : Fin I.1} {G : Graph I}

/-- A pair of directed rows ready for traversal, including all the consecutive edges,
bridges of both legs, and the initial face at the hub. -/
structure Ready (I : Instance) (G : Graph I) (h : Fin I.1)
    (v w : Fin (m + 1) → Fin I.1) : Prop where
  first : Leg I v (w 0) h
  second : Leg I w (v (Fin.last m)) h
  disjoint : ∀ i j, v i ≠ w j
  face : Blank (pts I) (w 0) (v 0) h
  near₁ : G.Adj (w 0) h
  near₂ : G.Adj h (v 0)
  path₁ : ∀ i, G.Adj (w 0) (v i)
  path₂ : ∀ j, G.Adj (v (Fin.last m)) (w j)
  row₁ : ∀ i : Fin m, G.Adj (v i.castSucc) (v i.succ)
  row₂ : ∀ j : Fin m, G.Adj (w j.castSucc) (w j.succ)

/-- From a ready pair of rows in a triangulation in general position, at most `2 * m`
flips reach a triangulation with exactly the hub spokes to both rows and the original
edges other than the first `m` spokes of each old pivot. -/
theorem Ready.finish (R : Ready I G h v w) (gp : GeneralPosition (pts I))
    (hg : IsTriangulation I G) :
    ∃ H, IsTriangulation I H ∧ Moves I G H (2 * m) ∧ ∀ z,
      z ∈ H.edgeSet ↔ (∃ i, z = s(h, v i)) ∨ (∃ j, z = s(h, w j)) ∨
        (z ∈ G.edgeSet ∧ (∀ i, i ≠ Fin.last m → z ≠ s(w 0, v i)) ∧
          ∀ j, j ≠ Fin.last m → z ≠ s(v (Fin.last m), w j)) := by
  obtain ⟨T,ht,mp,hb,full⟩ := R.first.traverse gp hg R.near₁ R.near₂ R.face R.path₁ R.row₁
  have path (j) : T.Adj (v (Fin.last m)) (w j) := by
    apply T.mem_edgeSet.mp
    refine (full _).mpr (.inr ⟨R.path₂ j,?_⟩)
    intro i hi he
    rcases Sym2.eq_iff.mp he with h | h
    · exact R.disjoint _ _ h.1
    · exact hi (R.first.inj h.1.symm)
  have row (j : Fin m) : T.Adj (w j.castSucc) (w j.succ) := by
    apply T.mem_edgeSet.mp
    refine (full _).mpr (.inr ⟨R.row₂ j,?_⟩)
    intro i _ he
    rcases Sym2.eq_iff.mp he with h | h
    · exact R.disjoint _ _ h.2.symm
    · exact R.disjoint _ _ h.1.symm
  have h₁ : T.Adj (v (Fin.last m)) h :=
    (T.mem_edgeSet.mp ((full _).mpr (.inl ⟨_,rfl⟩))).symm
  have h₂ : T.Adj h (w 0) := by
    apply T.mem_edgeSet.mp
    refine (full _).mpr (.inr ⟨R.near₁.symm,?_⟩)
    intro i _ he
    exact (Sym2.eq_iff.mp he).elim (fun h => R.first.diff h.1.symm) (fun h => R.first.free _ h.1)
  obtain ⟨H,hH,mq,_,last⟩ := R.second.traverse gp ht h₁ h₂ hb.swap path row
  refine ⟨H,hH,by rw [two_mul]; exact mp.add mq,fun z => ?_⟩
  rw [last,full]
  have keep (h : ∃ i, z = s(h, v i)) : ∀ j, j ≠ Fin.last m → z ≠ s(v (Fin.last m), w j) := by
    obtain ⟨i,rfl⟩ := h
    intro j _ he
    exact (Sym2.eq_iff.mp he).elim (fun h => R.first.free _ h.1) (fun h => R.second.free _ h.1)
  tauto

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
