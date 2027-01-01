/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Ideal.Prime

/-!
# Prime avoidance for subsets closed under addition and multiplication
-/

/-- **Prime avoidance.** Let `s` be a subset of a commutative ring with identity, closed under
addition and multiplication. Consider `n ≥ 1` ideals `p i`, indexed from zero, with `p i` prime
whenever `i.val ≥ 2`. For `n ≤ 2` no primality assumption is required.

If none of the ideals contains `s`, some element of `s` lies outside all of them. Equivalently,
if their union contains `s`, one of the ideals contains `s`.

Source: as stated on the repository page *Prime avoidance*
(`prime-ideals-and-radicals/prime-avoidance.md` under
`graph/roadmap/RingTheory/commutative-rings/ideals-and-ideal-operations`), which credits
[Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*
(Lemma (3.19), p. 13)][altman2013term] (not read; unverified). -/
theorem_wanted Ideal.prime_avoidance_of_add_mul_mem {R : Type*} [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) (s : Set R) (hadd : ∀ ⦃x y : R⦄, x ∈ s → y ∈ s → x + y ∈ s)
    (hmul : ∀ ⦃x y : R⦄, x ∈ s → y ∈ s → x * y ∈ s)
    (p : Fin n → Ideal R) (hp : ∀ i : Fin n, 2 ≤ i.val → (p i).IsPrime) :
    ((∀ i, ¬ s ⊆ (p i : Set R)) → ∃ x ∈ s, ∀ i, x ∉ p i) ∧
      (s ⊆ (⋃ i, (p i : Set R)) → ∃ i, s ⊆ (p i : Set R))
