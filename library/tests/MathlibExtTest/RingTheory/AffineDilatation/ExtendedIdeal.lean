/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AffineDilatation.ExtendedIdeal

/-!
# The induced map, the parameter zero, and a parameter that is a zero divisor in the base ring
-/

open AffineDilatation

variable {R : Type*} [CommRing R] (I : Ideal R)

/- The third statement is about the map that `R → R[I/a]` induces on the localizations. -/
example (a : R) : let f := algebraMap R (Ring I a)
    (Localization.awayMap f a).comp (algebraMap R (Localization.Away a)) =
      (algebraMap (Ring I a) (Localization.Away (f a))).comp f :=
  IsLocalization.map_comp _

/- The parameter zero is allowed. It gives the zero ring. -/
example : Subsingleton (Ring I (0 : R)) :=
  ⟨fun x y => (mul_injective_and_map_eq_span_and_awayMap_bijective I I.zero_mem).1 (by simp)⟩

/- In `ZMod 6` the product `2 * 3` is zero, so the image of `3` in the ring for `2` is zero. -/
example : algebraMap (ZMod 6) (Ring (Ideal.span {(2 : ZMod 6)}) 2) 3 = 0 := by
  let f := algebraMap (ZMod 6) (Ring (Ideal.span {(2 : ZMod 6)}) 2)
  have h : f 2 * f 3 = f 2 * 0 := by
    rw [← map_mul, mul_zero, show (2 * 3 : ZMod 6) = 0 from rfl, map_zero]
  exact (mul_injective_and_map_eq_span_and_awayMap_bijective _
    (Ideal.mem_span_singleton_self (2 : ZMod 6))).1 h
