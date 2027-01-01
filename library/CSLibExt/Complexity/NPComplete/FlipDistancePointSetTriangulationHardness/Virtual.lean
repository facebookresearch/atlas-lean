/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Edges

/-!
# Extending a double chain by virtual endpoints

Use increasing integer ranks in each row. Exterior vertices have rank `-1` or `m+1`.
They need not be distinct at the same rank. The only secant signs needed for two
exterior vertices in opposite rows are those for a pair on the same side of the chain.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry

variable {I : Instance} {m : ℕ}

/-- Two rows of `m+1` actual points each with disjoint partial labels. A labeled vertex
outside the actual rank range `[0,m]` can have rank only `-1` or `m+1`. -/
structure Lens (I : Instance) (m : ℕ) where
  row : Bool → Fin I.1 → Prop
  rank : Fin I.1 → ℤ
  atRow : Bool → Fin (m + 1) → Fin I.1
  label : ∀ r k, row r (atRow r k)
  index : ∀ r k, rank (atRow r k) = (k.val : ℤ)
  unique : ∀ r x y, row r x → row r y → 0 ≤ rank x → rank x ≤ m → rank x = rank y → x = y
  apart : ∀ x, row true x → row false x → False
  range : ∀ r x, row r x → -1 ≤ rank x ∧ rank x ≤ (m : ℤ) + 1

namespace Lens

variable (L : Lens I m)

/-- A rank is genuine when it is in either finite row's index range. -/
def RealRank (x : Fin I.1) : Prop := 0 ≤ L.rank x ∧ L.rank x ≤ m

/-- A point in the other row may be compared with a secant when it is genuine, or
when at least one endpoint is genuine and any exterior endpoint is on its side. -/
def Fits (a b x : Fin I.1) : Prop := L.RealRank x ∨ ((L.RealRank a ∨ L.RealRank b) ∧
  (L.RealRank a ∨ L.rank a = L.rank x) ∧ (L.RealRank b ∨ L.rank b = L.rank x))

/-- Upper secants have the tested point below, lower secants above. -/
def Side (r : Bool) (t : ℝ) : Prop := if r then t < 0 else 0 < t

/-- Secant signs against the opposite row and strictly intermediate actual points. -/
structure Ordered : Prop where
  across : ∀ r a b x, L.row r a → L.row r b → L.row (!r) x → L.rank a < L.rank b →
    L.Fits a b x → Side r (Orient (pts I) a b x)
  between : ∀ r a b x, L.row r a → L.row r b → L.row r x → L.rank a < L.rank x →
    L.rank x < L.rank b → Side r (Orient (pts I) a b x)

/-- A bridge joins unlike rows and has at least one genuine endpoint. -/
def Bridge (a b : Fin I.1) : Prop :=
  L.row true a ∧ L.row false b ∧ (L.RealRank a ∨ L.RealRank b)

variable {L} {a b c d : Fin I.1}

/-- Data of two opposite bridges in the order `a < c` above and `b < d` below. -/
structure Opposite (L : Lens I m) (a b c d : Fin I.1) : Prop where
  first : L.Bridge a d
  second : L.Bridge c b
  upper : L.rank a < L.rank c
  lower : L.rank b < L.rank d

private theorem ranks (h : L.Opposite a b c d) :
    -1 ≤ L.rank a ∧ L.rank a < L.rank c ∧ L.rank c ≤ (m : ℤ) + 1 ∧
    -1 ≤ L.rank b ∧ L.rank b < L.rank d ∧ L.rank d ≤ (m : ℤ) + 1 ∧
    (L.RealRank a ∨ L.RealRank d) ∧ (L.RealRank c ∨ L.RealRank b) :=
  ⟨(L.range _ _ h.first.1).1, h.upper, (L.range _ _ h.second.1).2,
    (L.range _ _ h.second.2.1).1, h.lower, (L.range _ _ h.first.2.1).2,
    h.first.2.2, h.second.2.2⟩

/-- In an ordered lens, opposite bridges give the four positive orientations of the
counterclockwise quadrilateral `a,b,d,c`. -/
theorem corners (ho : L.Ordered) (h : L.Opposite a b c d) :
    0 < Orient (pts I) a d c ∧ 0 < Orient (pts I) d a b ∧
    0 < Orient (pts I) c b d ∧ 0 < Orient (pts I) b c a := by
  have hr := ranks h
  unfold RealRank at hr
  have ha := h.first.1
  have hb := h.second.2.1
  have hc := h.second.1
  have hd := h.first.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [orient_swap_bc]
    exact neg_pos.mpr (ho.across true _ _ _ ha hc hd h.upper (by unfold Fits RealRank; omega))
  · rw [orient_cyclic (pts I) b d a]
    exact ho.across false _ _ _ hb hd ha h.lower (by unfold Fits RealRank; omega)
  · rw [← orient_cyclic (pts I) c b d]
    exact ho.across false _ _ _ hb hd hc h.lower (by unfold Fits RealRank; omega)
  · rw [orient_cyclic (pts I) a b c, orient_swap_bc]
    exact neg_pos.mpr (ho.across true _ _ _ ha hc hb h.upper (by unfold Fits RealRank; omega))

/-- Two opposite bridges of an ordered lens cross properly. -/
theorem crossing (ho : L.Ordered) (h : L.Opposite a b c d) : Crosses (pts I) a d c b := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := corners ho h
  rw [orient_swap_ab] at h₂ h₄
  exact ⟨.inr ⟨neg_pos.mp h₄, h₃⟩, .inl ⟨h₁, neg_pos.mp h₂⟩⟩

/-- In general position, if opposite bridges of an ordered lens occur on the two sides
of one flip, their ranks in each row are consecutive, including virtual endpoints. -/
theorem consecutive {G H : Graph I} (gp : GeneralPosition (pts I)) (ho : L.Ordered)
    (h : L.Opposite a b c d) (f : (flipGraph I).Adj G H) (had : G.Adj a d) (hcb : H.Adj c b) :
    L.rank c = L.rank a + 1 ∧ L.rank d = L.rank b + 1 := by
  have hr := ranks h
  unfold RealRank at hr
  have ha := h.first.1
  have hb := h.second.2.1
  have hc := h.second.1
  have hd := h.first.2.1
  obtain ⟨h₁,h₂,_⟩ := corners ho h
  have skip (r : Bool) (l u : ℤ) (h₀ : -1 ≤ l) (hm : u ≤ (m : ℤ) + 1) (hg : l + 1 < u) :
      ∃ x, L.row r x ∧ l < L.rank x ∧ L.rank x < u := by
    let j : Fin (m + 1) := ⟨(l + 1).toNat, by omega⟩
    refine ⟨L.atRow r j, L.label r j, ?_⟩
    rw [L.index]
    dsimp [j]
    omega
  constructor
  · by_contra hne
    obtain ⟨x, hx, hl, hu⟩ := skip true (L.rank a) (L.rank c) (by omega) (by omega) (by omega)
    apply no_interior (z := x) gp f had hcb (crossing ho h) h₁ h₂
    · rw [orient_cyclic (pts I) x d c, orient_swap_bc]
      exact neg_pos.mpr (ho.across true _ _ _ hx hc hd hu (by unfold Fits RealRank; omega))
    · rw [orient_swap_ab]
      exact neg_pos.mpr (ho.between true _ _ _ ha hc hx hl hu)
    · rw [orient_swap_bc]
      exact neg_pos.mpr (ho.across true _ _ _ ha hx hb hl (by unfold Fits RealRank; omega))
    · exact ho.across false _ _ _ hb hd hx h.lower (by unfold Fits RealRank; omega)
  · by_contra hne
    obtain ⟨x, hx, hl, hu⟩ := skip false (L.rank b) (L.rank d) (by omega) (by omega) (by omega)
    apply no_interior (z := x) gp f had hcb (crossing ho h) h₁ h₂
    · rw [orient_cyclic (pts I) x d c]
      exact ho.across false _ _ _ hx hd hc hu (by unfold Fits RealRank; omega)
    · rw [orient_swap_ab]
      exact neg_pos.mpr (ho.across true _ _ _ ha hc hx h.upper (by unfold Fits RealRank; omega))
    · rw [← orient_cyclic (pts I) a b x]
      exact ho.across false _ _ _ hb hx ha hl (by unfold Fits RealRank; omega)
    · exact ho.between false _ _ _ hb hd hx hl hu

end Lens

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
