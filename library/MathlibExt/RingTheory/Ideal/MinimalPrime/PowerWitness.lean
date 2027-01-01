/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-! # Power witnesses for minimal primes over an ideal -/

namespace MinimalPrimeTest

private theorem isMinimalPrime_iff {R : Type*} [CommSemiring R] (I P : Ideal R) [hP : P.IsPrime]
    (hIP : I ≤ P) : I.IsMinimalPrime P ↔ ∀ x ∈ P, ∃ s ∉ P, ∃ n : ℕ, s * x ^ n ∈ I := by
  constructor
  · intro h x hx
    let S := P.primeCompl ⊔ Submonoid.powers x
    have hmeet : ¬Disjoint (I : Set R) (S : Set R) := by
      intro hd
      obtain ⟨Q, hQ, hIQ, hQS⟩ := Ideal.exists_le_prime_disjoint I S hd
      have hQP : Q ≤ P := Set.disjoint_compl_right_iff_subset.mp
        (hQS.mono_right (show P.primeCompl ≤ S from le_sup_left))
      have hPQ : P ≤ Q := h.2 ⟨hQ, hIQ⟩ hQP
      exact hQS.notMem_of_mem_left (hPQ hx) (Submonoid.mem_sup_right (Submonoid.mem_powers x))
    obtain ⟨y, hy, hyS⟩ := Set.not_disjoint_iff.mp hmeet
    obtain ⟨s, hs, z, hz, rfl⟩ := Submonoid.mem_sup.mp hyS
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hz
    exact ⟨s, Ideal.mem_primeCompl_iff.mp hs, n, hy⟩
  · intro h
    refine ⟨⟨hP, hIP⟩, ?_⟩
    rintro Q ⟨hQ, hIQ⟩ hQP x hx
    obtain ⟨s, hs, n, hn⟩ := h x hx
    have hsQ : s ∉ Q := fun hmem => hs (hQP hmem)
    exact hQ.mem_of_pow_mem n ((hQ.mem_or_mem (hIQ hn)).resolve_left hsQ)

/-- Let `I` be an ideal of a nontrivial commutative ring `R` and `P` a prime ideal containing
`I`. Then `P` is minimal among the prime ideals containing `I` if and only if every `x ∈ P`
admits `s ∉ P` and a nonnegative integer `n` with `s * x ^ n ∈ I`. Every such exponent is
positive, even without assuming minimality. The nontriviality convention is explicit although
it already follows from the existence of the prime ideal `P`.

Source: [A. Badawi, *On 2-absorbing ideals of commutative rings*
(§2, Lemma 2.2, p. 419)][badawi2007absorbing] (not read; unverified). -/
public theorem criterion {R : Type*} [CommRing R] [_hR : Nontrivial R] (I P : Ideal R)
    [P.IsPrime] (hIP : I ≤ P) :
    (I.IsMinimalPrime P ↔ ∀ x ∈ P, ∃ s ∉ P, ∃ n : ℕ, s * x ^ n ∈ I) ∧
      ∀ (s x : R) (n : ℕ), s ∉ P → s * x ^ n ∈ I → 0 < n := by
  refine ⟨isMinimalPrime_iff I P hIP, ?_⟩
  intro s x n hs hn
  exact Nat.pos_of_ne_zero fun h => hs (hIP (by simpa [h] using hn))

end MinimalPrimeTest
