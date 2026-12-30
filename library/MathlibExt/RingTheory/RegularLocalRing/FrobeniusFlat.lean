/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.Flat
import MathlibExt.RingTheory.MiracleFlatnessMiracleFlatness
import MathlibExt.RingTheory.RegularLocalRing.CohenMacaulay
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Frobenius on a regular local ring is flat

For a regular local ring `A` of prime characteristic `p`, the Frobenius endomorphism `x ↦ x ^ p`
of `A` and all its iterates are flat. This is the easy direction of Kunz's theorem; the converse,
from a flat Frobenius to regularity, is not proved here.

## Main results

* `IsRegularLocalRing.flat_frobenius`: Frobenius on a regular local ring is flat.
* `IsRegularLocalRing.flat_iterateFrobenius`: every iterate of Frobenius on a regular local ring is
  flat.

## References

* E. Kunz, *Characterizations of regular local rings of characteristic p*, American Journal of
  Mathematics 91 (1969).
-/

@[expose] public section

open IsLocalRing

namespace IsRegularLocalRing

variable (A : Type*) [CommRing A] [IsRegularLocalRing A] (p : ℕ) [ExpChar A p]

/-- **Frobenius on a regular local ring is flat.** Let `A` be a regular local ring of characteristic
`p`, where `p` is a prime number. Then the Frobenius endomorphism `x ↦ x ^ p` of `A` is flat: `A` is
a flat module over itself when `a` acts on `x` as `a ^ p * x`. This is the easy direction of Kunz's
theorem.

The hypothesis on `p` is Mathlib's `ExpChar A p`, which `frobenius` asks for. It also allows `p = 1`
when `A` has characteristic zero, and Frobenius is then the identity.

Source: E. Kunz, *Characterizations of regular local rings of characteristic p*, American Journal of
Mathematics 91 (1969); formalized here. -/
theorem flat_frobenius : (frobenius A p).Flat := by
  -- From here on, `A` is an algebra over itself through Frobenius.
  let : Algebra A A := (frobenius A p).toAlgebra
  have : IsLocalHom (algebraMap A A) :=
    ⟨fun x hx ↦ (isUnit_pow_iff (expChar_ne_zero A p)).mp hx⟩
  have hrad : ((maximalIdeal A).map (algebraMap A A)).radical = maximalIdeal A :=
    le_antisymm ((maximalIdeal.isMaximal A).isPrime.radical_le_iff.mpr (map_maximalIdeal_le _))
      fun x hx ↦ ⟨p, Ideal.mem_map_of_mem (algebraMap A A) hx⟩
  have hdim : ringKrullDim (A ⧸ (maximalIdeal A).map (algebraMap A A)) = 0 := by
    rw [ringKrullDim_quotient, ← PrimeSpectrum.zeroLocus_radical, hrad, ← ringKrullDim_quotient]
    exact ringKrullDim_eq_zero_of_field (ResidueField A)
  exact MathlibExt.RingTheory.MiracleFlatnessMiracleFlatness.miracleFlatness A A
    (depth_eq_ringKrullDim A) (by rw [hdim, add_zero])

/-- **Every iterate of Frobenius on a regular local ring is flat.** Let `A` be a regular local ring
of characteristic `p`, where `p` is a prime number, and let `n` be a natural number. Then the `n`-th
iterate `x ↦ x ^ (p ^ n)` of the Frobenius endomorphism of `A` is flat; for `n = 0` it is the
identity.

The hypothesis on `p` is Mathlib's `ExpChar A p`, which `iterateFrobenius` asks for. It also allows
`p = 1` when `A` has characteristic zero, and every iterate is then the identity.

Source: E. Kunz, *Characterizations of regular local rings of characteristic p*, American Journal of
Mathematics 91 (1969); formalized here. -/
theorem flat_iterateFrobenius (n : ℕ) : (iterateFrobenius A p n).Flat := by
  induction n with
  | zero =>
    rw [iterateFrobenius_zero]
    exact .id A
  | succ n ih =>
    rw [iterateFrobenius_add, iterateFrobenius_one]
    exact (flat_frobenius A p).comp ih

end IsRegularLocalRing
