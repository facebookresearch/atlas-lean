/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Fold

/-!
# Joining the two extreme paths through one fan

The terminal triangulations have the same hub spokes. Every other surviving edge of
the first traversal was present at the start of the second, since the only changed
edges lay on the first path. Thus no edge of one terminal triangulation can cross an
edge of the other. Maximality identifies them.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry

variable {m : ℕ} {I : Instance} {G H : Graph I} {h : Fin I.1} {v w : Fin (m + 1) → Fin I.1}

/-- If two triangulations in general position have no crossing between an edge of the
first and one of the second then they coincide, by `isTriangulation_iff`. -/
theorem agree_of_compatible (gp : GeneralPosition (pts I)) (hg : IsTriangulation I G)
    (hh : IsTriangulation I H)
    (h : ∀ a b c d, G.Adj a b → H.Adj c d → ¬ Crosses (pts I) a b c d) : G = H := by
  apply hg.eq_of_le hh.prop
  intro a b hab
  by_contra hn
  obtain ⟨c,d,hcd,hc⟩ := ((isTriangulation_iff gp H).mp hh).2 a b hab.ne hn
  exact h _ _ _ _ hab hcd hc

/-- Reversing the role of the two rows changes an extreme bridge path in at most `4m`
flips, given a ready traversal for each triangulation in general position and agreement
on all edges of the first graph outside the two legs. -/
theorem Ready.join (gp : GeneralPosition (pts I)) (hg : IsTriangulation I G)
    (hh : IsTriangulation I H) (R : Ready I G h v w) (S : Ready I H h w v)
    (diff : ∀ z ∈ G.edgeSet, z ∉ H.edgeSet →
      (∃ i, z = s(w 0, v i)) ∨ ∃ j, z = s(v (Fin.last m), w j)) : Moves I G H (4 * m) := by
  obtain ⟨A,ha,ma,ea⟩ := R.finish gp hg
  obtain ⟨B,hb,mb,eb⟩ := S.finish gp hh
  have old (z) (hz : z ∈ A.edgeSet) (hn : z ∉ B.edgeSet) : z ∈ H.edgeSet := by
    rcases (ea _).mp hz with hv | hw | ⟨hg,hv,hw⟩
    · exact (hn ((eb _).mpr (.inr (.inl hv)))).elim
    · exact (hn ((eb _).mpr (.inl hw))).elim
    by_contra hno
    have second (j) (he : z = s(v (Fin.last m), w j)) : False := by
      have hj := by_contra fun hn => hw j hn he
      rw [he,hj,Sym2.eq_swap] at hno
      exact hno (S.path₂ _)
    rcases diff _ hg hno with ⟨i,hi⟩ | ⟨j,hj⟩
    · have hv' : i = Fin.last m := by_contra fun hn => hv i hn hi
      rw [hv',Sym2.eq_swap] at hi
      exact second 0 hi
    · exact second j hj
  have same : A = B := by
    apply agree_of_compatible gp ha hb
    intro a b c d hab hcd hc
    have hn : s(a,b) ∉ B.edgeSet := fun h =>
      ((isTriangulation_iff gp B).mp hb).1 _ _ _ _ h hcd hc
    have hn' : s(c,d) ∉ A.edgeSet := fun h =>
      ((isTriangulation_iff gp A).mp ha).1 _ _ _ _ hab h hc
    have hg' := old s(a,b) hab hn
    rcases (eb s(c,d)).mp hcd with hw | hv | ⟨he,_⟩
    · exact hn' ((ea _).mpr (.inr (.inl hw)))
    · exact hn' ((ea _).mpr (.inl hv))
    · exact ((isTriangulation_iff gp H).mp hh).1 _ _ _ _ hg' he hc
  subst B
  rw [show 4 * m = 2 * m + 2 * m by omega]
  exact ma.add mb.reverse

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
