/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FilteredComplexSpectralSequence.Representatives

/-!
# Cycles and boundaries of a page

Consider an increasing integer-indexed filtration by subcomplexes of an integer-indexed chain
complex of modules over a ring. A page class with zero differential lifts to a representative
whose boundary drops one more level. This lift represents a boundary on the current page exactly
when it is a relation on the next page.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.FilteredComplexesWanted.Construction

open _root_.CategoryTheory

universe u v

variable {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℤ} (F : Filtration C ℤ)

/-- The class of a page representative. -/
abbrev cl (r p n : ℤ) := (pageRelations F r p n).mkQ

/-- A representative already in the preceding filtration level is a page relation. -/
lemma low_relation {r p n : ℤ} (x : pageCycles F r p n) (hx : x.val ∈ filtrationPiece F (p - 1) n) :
    x ∈ pageRelations F r p n := by
  exact (relation_iff (x := x)).2 ⟨0, Submodule.zero_mem _, by simpa using hx⟩

/-- A successor-page representative gives a cycle on the current page. -/
lemma quotientD_weaken {r p n t m : ℤ} (ht : t = p - r) (hm : m = n - 1)
    (y : pageCycles F (r + 1) p n) :
    quotientD F r p n t m ht hm (cl F r p n (weaken F r p n y)) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).2 (low_relation F _ ?_)
  subst t m
  rw [show p - r - 1 = p - (r + 1) by omega]
  exact y.property.2

/-- A class with vanishing differential admits a successor-page representative. -/
lemma adjust {r p n t m : ℤ} (ht : t = p - r) (hm : m = n - 1) (x : pageCycles F r p n)
    (hx : quotientD F r p n t m ht hm (cl F r p n x) = 0) :
    ∃ y : pageCycles F (r + 1) p n, cl F r p n (weaken F r p n y) = cl F r p n x := by
  have hd := (relation_iff (F := F)).1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
  obtain rfl : n = m + 1 := by omega
  obtain ⟨b, hb, hdb⟩ := hd
  rw [show t + r - 1 = p - 1 by omega] at hb
  have hcycle : x.val - b ∈ pageCycles F (r + 1) p (m + 1) := by
    refine ⟨(filtrationPiece F p _).sub_mem x.property.1 (piece_mono F (by omega) _ hb), ?_⟩
    change (C.d _ (m + 1 - 1)).hom (x.val - b) ∈ filtrationPiece F (p - (r + 1)) _
    rw [show m + 1 - 1 = m by omega, map_sub,
      show p - (r + 1) = t - 1 by omega]
    exact hdb
  refine ⟨⟨_, hcycle⟩, (Submodule.Quotient.eq _).2 (low_relation F _ ?_)⟩
  change x.val - b - x.val ∈ filtrationPiece F (p - 1) _
  rw [sub_right_comm, sub_self, zero_sub]
  exact (filtrationPiece F (p - 1) _).neg_mem hb

variable {F} in
/-- A successor-page representative gives a boundary class on the current page exactly
when it belongs to the successor relations. -/
lemma incoming_iff {r p n t m : ℤ} (ht : p = t - r) (hm : n = m - 1)
    {x : pageCycles F (r + 1) p n} :
    (∃ a, quotientD F r t m p n ht hm a = cl F r p n (weaken F r p n x)) ↔
      x ∈ pageRelations F (r + 1) p n := by
  obtain rfl : m = n + 1 := by omega
  obtain rfl : t = p + r := by omega
  rw [relation_iff, show p + (r + 1) - 1 = p + r by omega]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨y, rfl⟩ := (pageRelations F r (p + r) (n + 1)).mkQ_surjective a
    obtain ⟨b, hb, h⟩ := (relation_iff (F := F)).1 ((Submodule.Quotient.eq _).1 ha.symm)
    refine ⟨y.val + b, (filtrationPiece F _ _).add_mem y.property.1
      (piece_mono F (by omega) _ hb), ?_⟩
    rw [map_add, ← sub_sub]
    exact h
  · rintro ⟨b, hb, h⟩
    have hdb : (C.d (n + 1) n).hom b ∈ filtrationPiece F p n := by
      rw [← sub_sub_cancel x.val ((C.d (n + 1) n).hom b)]
      exact (filtrationPiece F p n).sub_mem x.property.1 (piece_mono F (by omega) _ h)
    have hy : b ∈ pageCycles F r (p + r) (n + 1) := by
      refine ⟨hb, ?_⟩
      change (C.d _ (n + 1 - 1)).hom b ∈ filtrationPiece F (p + r - r) _
      rw [show n + 1 - 1 = n by omega, add_sub_cancel_right]
      exact hdb
    refine ⟨cl F r _ _ ⟨b, hy⟩, Eq.symm ((Submodule.Quotient.eq _).2 (low_relation F _ ?_))⟩
    exact h

end MathlibExt.CategoryTheory.FilteredComplexesWanted.Construction
