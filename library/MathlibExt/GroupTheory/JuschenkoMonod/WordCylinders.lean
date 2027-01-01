/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.ShiftSystem
import MathlibExt.Combinatorics.InfiniteWord.ThueMorseOverlapFree

/-! # Interval cylinders of the Thue–Morse subshift

The cylinders of a fixed shape form a finite clopen partition. Agreement on five consecutive
coordinates excludes any nonzero return shift of size at most four, by overlap-freeness.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set

/-- Configurations matching `y` at all integer coordinates in the inclusive interval `[l,r]`. -/
def wordCylinder (y : thueMorseSubshift.carrier) (l r : ℤ) : Set thueMorseSubshift.carrier :=
  {x | ∀ i, l ≤ i → i ≤ r → x.val i = y.val i}

/-- An interval cylinder is clopen in the Thue–Morse subshift. -/
theorem wordCylinder_clopen (y : thueMorseSubshift.carrier) (l r : ℤ) :
    IsClopen (wordCylinder y l r) := by
  let F (i : ℤ) (x : thueMorseSubshift.carrier) := x.val i
  convert isClopen_biInter_finset (s := Finset.Icc l r) (f := fun i => F i ⁻¹' {y.val i})
    (fun i _ => (isClopen_discrete _).preimage ((continuous_apply i).comp continuous_subtype_val))
    using 1
  ext x
  simp [wordCylinder, F, and_imp]

/-- Moving all points of an interval cylinder by `s` moves its interval by `-s` and its
reference configuration by the shift `s`. -/
theorem wordCylinder_shift (y : thueMorseSubshift.carrier) (l r s : ℤ) :
    (restrictedShift thueMorseSubshift s) '' wordCylinder y l r =
      wordCylinder (restrictedShift thueMorseSubshift s y) (l - s) (r - s) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩ i hl hr
    exact hx (s + i) (by omega) (by omega)
  · intro hz
    refine ⟨(restrictedShift thueMorseSubshift s).symm z, ?_, Homeomorph.apply_symm_apply ..⟩
    intro i hl hr
    have h := hz (i - s) (by omega) (by omega)
    change z.val (-s + i) = y.val i
    change z.val (i - s) = y.val (s + (i - s)) at h
    simpa only [sub_eq_neg_add, add_neg_cancel_left] using h

private theorem no_overlap (x : thueMorseSubshift.carrier) (s : ℤ) (p : ℕ) (hp : 0 < p) :
    ¬∀ i ≤ p, x.val (s + i) = x.val (s + p + i) := by
  obtain ⟨k, hk⟩ := exists_thueMorse_factor x s (2 * p + 1)
  intro h
  apply MetaMathlibExt.thueMorse_overlap_free k p hp
  intro i hi
  have h₁ := hk i (by omega)
  have h₂ := hk (p + i) (by omega)
  rw [Nat.cast_add, ← add_assoc, ← Nat.add_assoc] at h₂
  exact h₁.symm.trans ((h i hi).trans h₂)

private theorem disjoint_shift_lt (y : thueMorseSubshift.carrier) {l r a b : ℤ}
    (len : 4 ≤ r - l) (hab : a < b) (hsmall : b - a ≤ 4) :
    Disjoint ((restrictedShift thueMorseSubshift a) '' wordCylinder y l r)
      ((restrictedShift thueMorseSubshift b) '' wordCylinder y l r) := by
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, he⟩
  let p := (b - a).toNat
  have hp : (p : ℤ) = b - a := by dsimp [p]; omega
  apply no_overlap z l p (by omega)
  intro i hi
  have hr : l + (i : ℤ) ≤ r := by omega
  have h := congrFun (congrArg Subtype.val he) (l + i - a)
  change z.val (b + (l + i - a)) = x.val (a + (l + i - a)) at h
  rw [show b + (l + i - a) = l + p + i by omega, show a + (l + i - a) = l + i by omega] at h
  exact (hz _ (by omega) hr).trans ((hx _ (by omega) hr).symm.trans h.symm)

/-- Any two distinct shifts whose times differ by at most four carry an interval cylinder
of length at least five to disjoint sets. -/
theorem wordCylinder_disjoint (y : thueMorseSubshift.carrier) {l r a b : ℤ}
    (len : 4 ≤ r - l) (hne : a ≠ b) (hs : (b - a).natAbs ≤ 4) :
    Disjoint ((restrictedShift thueMorseSubshift a) '' wordCylinder y l r)
      ((restrictedShift thueMorseSubshift b) '' wordCylinder y l r) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact disjoint_shift_lt y len h (by omega)
  · exact (disjoint_shift_lt y len h (by omega)).symm

/-- There are only finitely many cylinders of any given interval shape. -/
theorem finite_wordCylinders (l r : ℤ) : Set.Finite (Set.range (fun y => wordCylinder y l r)) := by
  let read (x : thueMorseSubshift.carrier) (i : Finset.Icc l r) := x.val i.val
  have he (y : thueMorseSubshift.carrier) : wordCylinder y l r = read ⁻¹' {read y} := by
    ext x
    constructor
    · intro hx
      exact funext (fun i => hx _ (Finset.mem_Icc.mp i.property).1 (Finset.mem_Icc.mp i.property).2)
    · intro hx i hl hr
      exact congrFun hx ⟨i, Finset.mem_Icc.mpr ⟨hl, hr⟩⟩
  exact (finite_range (fun w : (Finset.Icc l r → Bool) => read ⁻¹' {w})).subset
    (fun _ ⟨y, hy⟩ => ⟨read y, (he y).symm.trans hy⟩)

end MathlibExt.GroupTheory.JuschenkoMonod
