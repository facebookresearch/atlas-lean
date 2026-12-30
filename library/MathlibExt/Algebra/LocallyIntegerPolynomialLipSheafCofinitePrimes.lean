/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomial
import Mathlib.NumberTheory.LSeries.PrimesInAP
import MathlibExt.Algebra.LocallyIntegerPolynomialCircuitCoeffDen

/-!
# Locally integer polynomial functions on cofinite sets of primes

A function that is locally integer polynomial on a cofinite neighborhood of every point
of a pairwise coprime set of integers containing all but finitely many positive primes is
locally integer polynomial on that set; cofinite subsets of the positive primes are the main
case. Dirichlet's theorem supplies infinitely many common prime nodes in the progressions
needed by the two-set gluing theorem.

## References

* Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
  Article A41, Corollary 5.
-/

namespace MetaMathlibExt

private theorem cofinite_primes_inter_progression (A B : Set ℤ)
    (hA : ({p : ℤ | Prime p ∧ 0 < p} \ A).Finite)
    (hB : ({p : ℤ | Prime p ∧ 0 < p} \ B).Finite)
    (a b : ℤ) (hcop : IsCoprime a b) (hab : a ≠ b) :
    (A ∩ B ∩ {w | ∃ m : ℤ, w = a + (b - a) * m}).Infinite := by
  have hdiff : IsCoprime a (b - a) := by
    simpa only [one_mul] using
      (IsCoprime.sub_mul_right_right_iff (x := a) (y := b) (z := 1)).mpr hcop
  let : NeZero (b - a).natAbs := ⟨by
    intro h
    apply sub_ne_zero.mpr hab.symm
    exact Int.natAbs_eq_zero.mp h⟩
  have hunit : IsUnit (a : ZMod (b - a).natAbs) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime]
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_natCast] using
      (Int.isCoprime_iff_nat_coprime.mp hdiff).symm
  have hinf : ({p : ℤ | Prime p ∧ 0 < p} ∩
      {w | ∃ m : ℤ, w = a + (b - a) * m}).Infinite := by
    refine ((Nat.infinite_setOfPred_prime_and_eq_mod hunit).image
      (Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℤ)).injOn).mono ?_
    rintro _ ⟨p, ⟨hp, hpa⟩, rfl⟩
    refine ⟨⟨Nat.prime_iff_prime_int.mp hp, by exact_mod_cast hp.pos⟩, ?_⟩
    have hmod : (p : ℤ) ≡ a [ZMOD ((b - a).natAbs : ℤ)] :=
      (ZMod.intCast_eq_intCast_iff (p : ℤ) a (b - a).natAbs).mp (by simpa using hpa)
    obtain ⟨m, hm⟩ := Int.natAbs_dvd.mp (Int.modEq_iff_dvd.mp hmod.symm)
    exact ⟨m, by linarith⟩
  refine (hinf.sdiff (hA.union hB)).mono ?_
  rintro w ⟨⟨hwP, hw⟩, hmiss⟩
  exact ⟨⟨by_contra fun h ↦ hmiss (Or.inl ⟨hwP, h⟩),
    by_contra fun h ↦ hmiss (Or.inr ⟨hwP, h⟩)⟩, hw⟩

@[expose] public section

/-- **Locally integer polynomial functions on cofinite sets of primes.** Let $P$ be the set of
positive prime numbers in $\mathbb{Z}$, let $U \subseteq \mathbb{Z}$ be pairwise coprime (any
two distinct elements of $U$ are coprime) with $P \setminus U$ finite, let
$f : \mathbb{Z} \to \mathbb{Z}$, and for $S \subseteq \mathbb{Z}$ write $\mathrm{LIP}(S)$ for the
ring of locally integer polynomial (LIP) functions $S \to \mathbb{Z}$. Then the restriction of
$f$ to $U$ lies in $\mathrm{LIP}(U)$ if and only if every $a \in U$ lies in some $W \subseteq U$
with $P \setminus W$ finite such that the restriction of $f$ to $W$ lies in $\mathrm{LIP}(W)$.

The main case is $U \subseteq P$ with $P \setminus U$ finite, which is Borisov's Corollary 5;
distinct positive primes are coprime. In the cofinite topology on $P$ the nonempty open sets are
the subsets with finite complement, so there this says that a function which is LIP on an open
neighbourhood of each point of a nonempty open set $U$ is LIP on $U$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Corollary 5 (`integers-2025-A41-cor-5`), stated there for $U \subseteq P$. -/
public theorem lip_sheaf_cofinite_primes (U : Set ℤ) (hUS : U.Pairwise IsCoprime)
    (hU : ({p : ℤ | Prime p ∧ 0 < p} \ U).Finite) (f : ℤ → ℤ) :
    (∀ a ∈ U, ∃ W ⊆ U, a ∈ W ∧ ({p : ℤ | Prime p ∧ 0 < p} \ W).Finite ∧
      W.domRestrict f ∈ lipSubring W) ↔ U.domRestrict f ∈ lipSubring U
    := by
  refine lip_sheaf_of_infinite_progression_intersections
    (fun W ↦ ({p : ℤ | Prime p ∧ 0 < p} \ W).Finite) hU f ?_
  intro A B hA hB a ha b hb hab
  exact cofinite_primes_inter_progression A B hA hB a b (hUS ha hb hab) hab

end

end MetaMathlibExt
