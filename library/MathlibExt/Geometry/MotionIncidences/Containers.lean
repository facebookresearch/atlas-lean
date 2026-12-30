/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.HeavyFamilies
public import MathlibExt.Geometry.MotionIncidences.PointCutoff
import MathlibExt.Geometry.MotionIncidences.TwoForms
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Families of lines through a point or on a surface

We bound the overlap of two distinct point stars using the intersection
of two distinct lines. For distinct line sets cut out by irreducible forms
of degree at most two, the bound for relatively prime forms gives at most
four common lines.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "V" => (Fin 4 → ℝ)
local notation "Poly" => MvPolynomial (Fin 4) ℝ

/-- All sets of projective lines through a given projective point,
as the point varies. -/
@[expose] public def pointSets : Set (Set Line) :=
  {U | ∃ x : V, x ≠ 0 ∧ U = {L | x ∈ L.val}}

/-- Line sets of the real projective surfaces defined by irreducible
homogeneous forms of degree at most two. -/
@[expose] public def surfaces : Set (Set Line) :=
  {U | ∃ (F : Poly) (d : ℕ), d ≤ 2 ∧ F.IsHomogeneous d ∧ Irreducible F ∧
    U = {L | Contains F L}}

/-- Two distinct members of the point family have overlap at most four. -/
public theorem pointSets_overlap : OverlapFour pointSets := by
  rintro U ⟨x, hx, rfl⟩ W ⟨y, hy, rfl⟩ h T ht
  by_contra! hT
  obtain ⟨A, ha, B, hb, hn⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
  have h₁ : x ∈ A.val ⊓ B.val := ⟨(ht A ha).1, (ht B hb).1⟩
  have h₂ : y ∈ A.val ⊓ B.val := ⟨(ht A ha).2, (ht B hb).2⟩
  apply h
  ext L
  exact ⟨fun hl => contains_intersection hn h₁ hx hl h₂,
    fun hl => contains_intersection hn h₂ hy hl h₁⟩

private theorem mono {F G : Poly} {L : Line} (h : F ∣ G) (hL : Contains F L) :
    Contains G L := by
  obtain ⟨H, rfl⟩ := h
  exact (contains_mul F H L).mpr (.inl hL)

/-- Two distinct members of the low-degree surface family have overlap
at most four. -/
public theorem surfaces_overlap : OverlapFour surfaces := by
  rintro U ⟨F, d, hd, hF, hf, rfl⟩ W ⟨G, e, he, hG, hg, rfl⟩ hn T ht
  by_cases h : F ∣ G
  · apply (hn ?_).elim
    ext L
    exact ⟨mono h, mono (hf.associated_of_dvd hg h).symm.dvd⟩
  exact (common_lines hF hG hf.ne_zero hg.ne_zero
    (hf.isRelPrime_iff_not_dvd.mpr h) T ht).trans (Nat.mul_le_mul hd he)

end MathlibExt.Geometry.MotionIncidences
