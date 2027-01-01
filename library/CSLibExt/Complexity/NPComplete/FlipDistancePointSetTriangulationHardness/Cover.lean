/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Caps
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Barrier

/-!
# Recovering a vertex cover from a short flip walk

Both endpoints have all shields. The initial triangulation has an initial extreme
bridge in every lens, and the final graph has the opposite bridge in each active lens.
The walk itself need not keep any rim.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

/-- Positions of the left neighbors of a hub, nearest first. -/
def leftPos {n : ℕ} (i : Fin (depth n)) : Pos n := ⟨i.val + 2, by omega⟩

namespace Model

open Internal.Geometry

variable {n k : ℕ} {t : Coeff n} {I : Instance} (M : Model t I) {G H : Graph I}

/-- One barrier for each choice of a hub and a left neighbor. -/
def shield (p : Fin n × Fin (depth n)) :=
  s(M.idx (tip p.1 0), M.idx (tip p.1 (leftPos p.2)))

/-- All the designated barriers are present in this graph. -/
def Closed (G : Graph I) := ∀ p, M.shield p ∈ G.edgeSet

/-- The bridge between the last upper and first lower vertex for `false`, and the
first upper and last lower vertex for `true`. -/
def Extreme (G : Graph I) (e : Slot n) (b : Bool) :=
  G.Adj (M.idx (rowPt e true (if b then 0 else Fin.last _)))
    (M.idx (rowPt e false (if b then Fin.last _ else 0)))

private theorem distinct : Function.Injective M.shield := by
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  simp only [shield, Sym2.eq_iff, M.idx.injective.eq_iff, tip_eq] at h
  rcases h with ⟨⟨rfl,_⟩,_,he⟩ | ⟨⟨_,he⟩,_⟩
  · have hc := congrArg Fin.val he
    simp only [leftPos, Nat.add_right_cancel_iff] at hc
    rw [Fin.ext hc]
  · have hc := congrArg Fin.val he
    simp [leftPos] at hc

private theorem paid (gp : GeneralPosition (pts I)) (hg : IsTriangulation I G)
    {u : Fin n} {y : Vertex n} (hy : ¬ InCap u y) (he : G.Adj (M.idx (tip u 1)) (M.idx y))
    (i : Fin (depth n)) : M.shield (u,i) ∉ G.edgeSet := by
  intro hs
  have h : (1 : Pos n) < leftPos i := by
    change (1 : ℕ) < i.val + 2
    omega
  exact ((isTriangulation_iff gp G).mp hg).1 _ _ _ _ (G.mem_edgeSet.mp hs) he
    (M.escape (by exact Fin.zero_lt_one) h hy)

private theorem meets (gp : GeneralPosition (pts I)) (hg : IsTriangulation I G)
    {e : Slot n} (ha : M.Access e G) :
    ∃ u, (u = e.lo ∨ u = e.hi) ∧ ∀ i, M.shield (u,i) ∉ G.edgeSet := by
  obtain ⟨x,y,hx,hy,he⟩ := ha
  obtain ⟨u,hu,rfl⟩ : ∃ u, (u = e.lo ∨ u = e.hi) ∧ x = tip u 1 := by
    rcases hx with rfl | rfl
    · exact ⟨e.lo,.inl rfl,by rw [tip,cap_one]⟩
    · exact ⟨e.hi,.inr rfl,by rw [tip,cap_one]⟩
  refine ⟨u,hu,M.paid gp hg ?_ he⟩
  rintro ⟨i,rfl⟩
  apply he.ne
  apply congrArg M.idx
  rcases hy with hm | hl | hr
  · contradiction
  · rw [← cap_one e.lo] at hl
    obtain ⟨_,rfl⟩ := tip_eq.mp (show tip u i = tip e.lo 1 from hl)
    rfl
  · rw [← cap_one e.hi] at hr
    obtain ⟨_,rfl⟩ := tip_eq.mp (show tip u i = tip e.hi 1 from hr)
    rfl

private theorem signs {e : Slot n} (hs : M.Extreme G e false) (hf : M.Extreme H e true) :
    (∀ k, (M.lens e).Minus G k) ∧ (∀ k, (M.lens e).Plus H k) := by
  let L := M.lens e
  have both (i j : Step n) : L.Bridge (L.atRow true i) (L.atRow false j) := by
    refine ⟨L.label _ _,L.label _ _,.inl ?_⟩
    rw [Lens.RealRank, L.index]
    omega
  constructor
  · intro k
    refine ⟨L.atRow true (Fin.last _), L.atRow false 0, hs, both _ _, ?_, ?_⟩
    · rw [L.index, Fin.val_last]; omega
    · rw [L.index, Fin.val_zero]; omega
  · intro k
    refine ⟨L.atRow true 0, L.atRow false (Fin.last _), hf, both _ _, ?_, ?_⟩
    · rw [L.index, Fin.val_zero]; omega
    · rw [L.index, Fin.val_last]; omega

/-- For clean coordinates with at least three numbered vertices, any walk within the
allowance from a triangulation with all shields and initial bridges to a graph with
all shields and opposite active bridges yields at most `k` hubs covering the active
pairs, provided `k ≤ n`. -/
theorem cover (ht : Clean t) (hn : 3 ≤ I.1) (hk : k ≤ n) (active : Slot n → Prop)
    (hg : IsTriangulation I G) (cs : M.Closed G) (cf : M.Closed H)
    (hs : ∀ e, M.Extreme G e false) (hf : ∀ e, active e → M.Extreme H e true)
    (w : (flipGraph I).Walk G H) (hw : w.length ≤ allowance n k) :
    ∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ e, active e → e.lo ∈ S ∨ e.hi ∈ S := by
  classical
  let S := Finset.univ.filter fun u : Fin n =>
    ∃ T ∈ w.support, ∀ i, M.shield (u,i) ∉ T.edgeSet
  let P := S ×ˢ (Finset.univ : Finset (Fin (depth n)))
  let B := P.image M.shield
  have gp := M.gp ht hn
  have count := round_trips gp hg w B
  have missing (e) (he : e ∈ B) : ∃ T ∈ w.support, e ∉ T.edgeSet := by
    obtain ⟨⟨u,i⟩,hp,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_,T,ht',h⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
    exact ⟨T,ht',h i⟩
  have present (U : Graph I) (hU : M.Closed U) (e) (he : e ∈ B) : e ∈ U.edgeSet := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
    exact hU p
  have cost := (count (present _ cs) (present _ cf) missing).trans hw
  simp only [B, P, Finset.card_image_of_injective _ M.distinct, Finset.card_product,
    Finset.card_univ, Fintype.card_fin] at cost
  rw [mul_comm S.card, ← mul_assoc] at cost
  refine ⟨S,hubs_le cost,?_⟩
  intro e he
  obtain ⟨h₁,h₂⟩ := M.signs (hs e) (hf e he)
  obtain ⟨T,ht',ha⟩ := M.access ht hn hg w (hw.trans_lt (lens_cost hk)) h₁ h₂
  obtain ⟨u,hu,hd⟩ := M.meets gp (state_tri hg w ht') ha
  have h : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,T,ht',hd⟩
  rcases hu with rfl | rfl
  · exact .inl h
  · exact .inr h

end Model

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
