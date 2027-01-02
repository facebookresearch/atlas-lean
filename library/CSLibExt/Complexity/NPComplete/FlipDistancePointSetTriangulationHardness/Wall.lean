/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Cluster

/-!
# Low edges of the retained boundary

No retained chord crosses the closing edge of a cap. At a lens, an edge crossing the
rim has at least one endpoint in a different group: every chord between corners is
present in one of the two locally planar fillings, both of which contain the rim.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Core

open Internal.Geometry

variable {n : ℕ} {t : Coeff n} {I : Instance} {M : Model t I} {w : Option (Fin n)}
  (C : Core M w) {z : Fin C.small.1 → ℝ}

private theorem cap_nonpos (u : Fin n) (i : Fin C.small.1) :
    Orient (pts I) (M.atCap u (start w u)) (M.atCap u (lastPos n)) (C.embed i) ≤ 0 := by
  apply le_of_not_gt
  intro h
  obtain ⟨k,hk,hk',he⟩ := (M.cap_positive u (start_lt w u) _).mp h
  have keep := (C.image (tip u k)).mp ⟨i,he⟩
  rcases (keep_tip w u k).mp keep with rfl | rfl | ⟨hw,rfl⟩
  · exact hk.not_ge (Fin.zero_le _)
  · exact lt_irrefl _ hk'
  · simp [start,hw] at hk

private theorem between_corners (M : Model t I) (e : Slot n) (r s r' s' : Bool)
    (hne : M.endPt e s r ≠ M.endPt e s' r') :
    ∃ b, M.filled e b (M.endPt e s r) (M.endPt e s' r') ∨
      M.filled e b (M.endPt e s' r') (M.endPt e s r) := by
  have pair (a c : Bool) : M.filled e (!a) (M.endPt e a true) (M.endPt e c false) := by
    exact .inr ⟨_,_,.inl (by rw [Bool.not_not]),rfl,rfl⟩
  cases r <;> cases r'
  · cases s <;> cases s' <;> first | exact (hne rfl).elim |
      exact ⟨false,M.rim_filled _ _ (.inl ⟨false,rfl,rfl⟩)⟩ |
      exact ⟨false,(M.rim_filled _ _ (.inl ⟨false,rfl,rfl⟩)).symm⟩
  · exact ⟨_,.inr (pair s' s)⟩
  · exact ⟨_,.inl (pair s s')⟩
  · cases s <;> cases s' <;> first | exact (hne rfl).elim |
      exact ⟨false,M.rim_filled _ _ (.inl ⟨true,rfl,rfl⟩)⟩ |
      exact ⟨false,(M.rim_filled _ _ (.inl ⟨true,rfl,rfl⟩)).symm⟩

private theorem no_rim (ht : Clean t) (e : Slot n) {a b c d : Fin C.small.1}
    (hr : M.Rim e (C.embed a) (C.embed b)) (hc : c ∈ C.group (.inr e))
    (hd : d ∈ C.group (.inr e)) : ¬ Crosses (pts C.small) a b c d := by
  intro cr
  have h : Crosses (pts I) (C.embed a) (C.embed b) (C.embed c) (C.embed d) := by
    simpa only [Crosses, Orient, C.coords] using cr
  obtain ⟨r,s,hs⟩ := C.four hc
  obtain ⟨r',s',hs'⟩ := C.four hd
  rw [← C.vertex_idx c,← C.vertex_idx d,hs,hs'] at h
  obtain ⟨k,hk⟩ := between_corners M e r s r' s' h.distinct.2.1
  have ht' := (M.tiling e k ht (M.gp ht C.three_full)).planar
  rcases M.rim_filled e k hr with hr | hr <;> rcases hk with hk | hk
  · exact ht' _ _ _ _ hr hk h
  · exact ht' _ _ _ _ hr hk h.swap_right
  · exact ht' _ _ _ _ hr hk h.swap_left
  · exact ht' _ _ _ _ hr hk h.swap_left.swap_right

private theorem low_side (ht : Clean t) (h : ∀ r, Supported (pts C.small) z (C.group r))
    {r : Zone n} {a b : Fin C.small.1} (he : M.sideEdge w r (C.embed a) (C.embed b)) :
    Low (pts C.small) z a b := by
  cases r with
  | inl u =>
    intro c d hc
    obtain ⟨ha,hb⟩ := he
    have hn (i) : Orient (pts C.small) a b i ≤ 0 := by
      have hh := C.cap_nonpos u i
      rw [← ha,← hb] at hh
      simpa only [Orient,C.coords] using hh
    exact (hc.2.elim (fun h => h.1.not_ge (hn c)) (fun h => h.2.not_ge (hn d))).elim
  | inr e =>
    have mem (i r s) (hh : C.embed i = M.endPt e s r) : i ∈ C.group (.inr e) := by
      change mark (M.idx.symm (C.embed i)) = .inr e
      rw [hh,Model.endPt,M.idx.symm_apply_apply]; rfl
    apply (h (.inr e)).low _ _ (fun _ _ hc hd => C.no_rim ht e he hc hd)
    · rcases he with ⟨r,ha,_⟩ | ⟨s,ha,_⟩
      · exact mem a r false ha
      · exact mem a false s ha
    · rcases he with ⟨r,_,hb⟩ | ⟨s,_,hb⟩
      · exact mem b r true hb
      · exact mem b true s hb

/-- Supporting every macro group in a clean model makes each core rim edge strictly
lower than every crossing chord. -/
theorem rim_low (ht : Clean t) (h : ∀ r, Supported (pts C.small) z (C.group r))
    (a b : Fin C.small.1) (he : C.rim.Adj a b) : Low (pts C.small) z a b := by
  change (M.walls w).Adj (C.embed a) (C.embed b) at he
  obtain ⟨r,he|he⟩ := from_bundle he
  · exact C.low_side ht h he
  · exact Low.symm (C.gp (M.gp ht C.three_full)) (C.low_side ht h he)

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Core
