/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.ThueMorseMinimal
public import MathlibExt.GroupTheory.JuschenkoMonod.OrbitEmbedding
import Mathlib.Algebra.Group.Int.TypeTags

/-! # The shift homeomorphism and its free dense orbits

Integer shifts restrict to homeomorphisms of a subshift. On the two-sided Thue–Morse
subshift, all these orbits are free and every positive orbit tail is dense.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set SymbolicDynamics.FullShift

/-- Translation by `n` on a two-sided binary subshift, with inverse translation by `-n`. -/
def restrictedShift (Y : Subshift Bool ℤ) (n : ℤ) : Y.carrier ≃ₜ Y.carrier where
  toFun x := ⟨shift n x.val, Y.mapsTo n x.property⟩
  invFun x := ⟨shift (-n) x.val, Y.mapsTo (-n) x.property⟩
  left_inv x := Subtype.ext (by
    change shift (-n) (shift n x.val) = x.val
    rw [← shift_add, add_neg_cancel, shift_zero])
  right_inv x := Subtype.ext (by
    change shift n (shift (-n) x.val) = x.val
    rw [← shift_add, neg_add_cancel, shift_zero])
  continuous_toFun := ((continuous_shift n).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_shift (-n)).comp continuous_subtype_val).subtype_mk _

private def shiftHom (Y : Subshift Bool ℤ) : Multiplicative ℤ →* (Y.carrier ≃ₜ Y.carrier) where
  toFun n := restrictedShift Y n.toAdd
  map_one' := Homeomorph.ext fun x => Subtype.ext (shift_zero x.val)
  map_mul' a b := Homeomorph.ext fun x => Subtype.ext (by
    change shift (a.toAdd + b.toAdd) _ = shift a.toAdd (shift b.toAdd x.val)
    rw [add_comm, shift_add])

/-- The `n`th integer power of the unit shift is translation by `n` on a two-sided subshift. -/
theorem restrictedShift_zpow (Y : Subshift Bool ℤ) (n : ℤ) :
    restrictedShift Y 1 ^ n = restrictedShift Y n := by
  simpa [shiftHom] using
    (map_zpow (shiftHom Y) (Multiplicative.ofAdd (1 : ℤ)) n).symm

/-- Every orbit of the unit shift on the Thue–Morse subshift is free. -/
theorem thueMorseOrbit_injective (p : thueMorseSubshift.carrier) :
    Function.Injective (orbitPoint (restrictedShift thueMorseSubshift 1) p) := by
  intro a b hab
  simp only [orbitPoint, restrictedShift_zpow] at hab
  have he : shift a p.val = shift b p.val := congrArg Subtype.val hab
  have hzero : a - b = 0 := thueMorseSubshift_free p (by
    rw [sub_eq_add_neg, shift_add, he, ← shift_add, add_neg_cancel, shift_zero])
  omega

/-- The orbit of each point in the Thue–Morse subshift is dense. -/
theorem thueMorseOrbit_dense (p : thueMorseSubshift.carrier) :
    DenseRange (orbitPoint (restrictedShift thueMorseSubshift 1) p) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U ho hn
  obtain ⟨n, _, h⟩ := thueMorseSubshift_return p ho hn 0
  exact ⟨_, h, n, by rw [orbitPoint, restrictedShift_zpow]; rfl⟩

end MathlibExt.GroupTheory.JuschenkoMonod
