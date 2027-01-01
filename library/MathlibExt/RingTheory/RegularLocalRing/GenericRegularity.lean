/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import MathlibExt.RingTheory.RegularLocalRing.FormallySmooth
import MathlibExt.RingTheory.Smooth.IsSmoothAtOfAway

/-!
# Generic regularity of finitely generated domains

A finitely generated domain over a field of characteristic zero becomes smooth over the field after
inverting a nonzero element, so it is regular at every prime outside the zero locus of that element
(`Algebra.exists_ne_zero_isRegularLocalRing`).

## References

* [R. Hartshorne, *Algebraic Geometry* (Chapter II, Corollary
  8.16)][hartshorne1977algebraicGeometry] (not read; unverified).
-/

@[expose] public section

namespace Algebra

/-- **Generic regularity.** A finitely generated domain `A` over a field `K` of characteristic zero
has a nonzero element `t` such that the local ring of `A` at every prime not containing `t` is
regular. The algebra `A` is smooth over `K` after inverting some nonzero element `t`
(`MathlibExt.RingTheory.exists_smooth_away`), so it is smooth at every prime not containing `t`, and
formally smooth local rings of a finite type algebra over a field are regular
(`MathlibExt.RingTheory.isRegularLocalRing_of_formallySmooth`).

Source: [R. Hartshorne, *Algebraic Geometry* (Chapter II, Corollary
8.16)][hartshorne1977algebraicGeometry] (not read; unverified), for varieties over an algebraically
closed field; formalized here. -/
theorem exists_ne_zero_isRegularLocalRing {K A : Type*} [Field K] [CharZero K] [CommRing A]
    [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] :
    ∃ t : A, t ≠ 0 ∧ ∀ (Q : Ideal A) [Q.IsPrime], t ∉ Q →
      IsRegularLocalRing (Localization.AtPrime Q) := by
  obtain ⟨t, ht, hsm⟩ := MathlibExt.RingTheory.exists_smooth_away (F := K) (A := A)
  refine ⟨t, ht, fun Q _ htQ ↦ ?_⟩
  have : Algebra.FormallySmooth K (Localization.AtPrime Q) :=
    isSmoothAt_of_formallySmooth_localizationAway (R := K) t Q htQ
  exact MathlibExt.RingTheory.isRegularLocalRing_of_formallySmooth (F := K) Q

end Algebra
