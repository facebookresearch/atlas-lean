/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import MathlibExt.RingTheory.IntegrallyClosed.AssociatedPrimes

/-!
# A Noetherian normal domain is the intersection of its height-one localizations

Let `R` be a Noetherian integrally closed domain with fraction field `F`. An element of `F` that
lies in the localization `R_P` for every prime `P` of height one lies in `R`
(`IsIntegrallyClosed.exists_algebraMap_eq_of_forall_height_eq_one`).

The proof uses that every associated prime of `R / (a)`, for `a ≠ 0`, has height one
(`IsIntegrallyClosed.height_eq_one_of_mem_associatedPrimes`): if `c / a` is not in `R`, the class
of `c` in `R / (a)` is nonzero, so its annihilator lies in an associated prime `P`, and `c / a`
is not in `R_P`.

## References

* [H. Matsumura, *Commutative Ring Theory* (Theorem 11.5)][matsumura1987commutativeRingTheory]
  (not read; unverified).
* [B. Conrad, *Minimal models for elliptic curves* (Theorem 2.6 and its proof,
  p. 3)][conrad2015minimal] (not read; unverified).
-/

@[expose] public section

namespace IsIntegrallyClosed

/-- **A Noetherian normal domain is the intersection of its height-one localizations.** Let `R`
be a Noetherian integrally closed domain with fraction field `F`, and let `x ∈ F`. If for every
prime `P` of `R` of height one there are `s ∉ P` and `b ∈ R` with `s x = b`, that is, `x` lies in
the localization `R_P`, then `x` lies in `R`.

Source: [H. Matsumura, *Commutative Ring Theory* (Theorem
11.5)][matsumura1987commutativeRingTheory] (not read; unverified) and [B. Conrad, *Minimal models
for elliptic curves* (Theorem 2.6 and its proof, p. 3)][conrad2015minimal] (not read; unverified);
formalized here. -/
theorem exists_algebraMap_eq_of_forall_height_eq_one {R F : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Field F] [Algebra R F] [IsFractionRing R F]
    (x : F) (hx : ∀ P : Ideal R, P.IsPrime → P.height = 1 →
      ∃ s ∉ P, ∃ b : R, algebraMap R F s * x = algebraMap R F b) :
    ∃ r : R, algebraMap R F r = x := by
  obtain ⟨c, a, ha, rfl⟩ := IsFractionRing.div_surjective R x
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have haF : algebraMap R F a ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha
  by_cases hc : c ∈ Ideal.span {a}
  · obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hc
    exact ⟨b, by rw [map_mul, mul_div_assoc, div_self haF, mul_one]⟩
  · exfalso
    have hm : (Ideal.Quotient.mk (Ideal.span {a}) c) ≠ 0 := by
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨P, hP, hann⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hm
    obtain ⟨s, hsP, b, hb⟩ := hx P hP.isPrime (height_eq_one_of_mem_associatedPrimes ha0 hP)
    have hsc : s * c ∈ Ideal.span {a} := by
      refine Ideal.mem_span_singleton'.mpr ⟨b, IsFractionRing.injective R F ?_⟩
      rw [map_mul, map_mul, ← hb, mul_assoc, div_mul_cancel₀ _ haF]
    refine hsP (hann ?_)
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hsc

end IsIntegrallyClosed
