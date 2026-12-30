/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Flat.AbsolutelyFlat
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Tests for absolutely flat commutative rings

A field is absolutely flat, and then modules in a larger universe are flat too. The ring `ℤ` is
not absolutely flat, since multiplication by `2` is not injective on `ZMod 2`, although `ℤ` is
weakly étale over itself in the sense of `Algebra.WeaklyEtale`.
-/

namespace MathlibExtTest.RingTheory.Flat.AbsolutelyFlat

-- The definition unfolds to flatness of every module in the universe of the ring.
example (R : Type) [CommRing R] :
    IsAbsolutelyFlat R ↔ ∀ (M : Type) [AddCommGroup M] [Module R M], Module.Flat R M :=
  isAbsolutelyFlat_iff R

-- A field is absolutely flat: modules over a field are free, hence flat.
example (K : Type*) [Field K] : IsAbsolutelyFlat K :=
  ⟨fun _ _ _ => inferInstance⟩

-- Over an absolutely flat ring in `Type`, a module in `Type 1` is flat as well.
example (M : Type 1) [AddCommGroup M] [Module ℚ M] : Module.Flat ℚ M :=
  have : IsAbsolutelyFlat ℚ := ⟨fun _ _ _ => inferInstance⟩
  IsAbsolutelyFlat.flat M

-- The ring `ℤ` is not absolutely flat: `ZMod 2` is not flat over `ℤ`, because multiplication by
-- the nonzero integer `2` sends both `1` and `0` to `0`.
example : ¬ IsAbsolutelyFlat ℤ := by
  intro h
  have := h.out (ZMod 2)
  have hreg : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero two_ne_zero)
  exact absurd (hreg (show (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2) by decide))
    (by decide)

-- The ring-map notion is different: `ℤ` is weakly étale over itself.
example : Algebra.WeaklyEtale ℤ ℤ := inferInstance

end MathlibExtTest.RingTheory.Flat.AbsolutelyFlat
