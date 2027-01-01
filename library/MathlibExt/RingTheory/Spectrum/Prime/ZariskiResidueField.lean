/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The prime spectrum of a commutative ring and its residue fields

Mathlib's `PrimeSpectrum` carries the Zariski topology, and `Ideal.ResidueField` is the residue
field at a prime. This module describes both in elementary terms: the points, the closed sets, the
principal opens and their localizations, and the residue fields as fraction fields.

## Main result

* `PrimeSpectrum.zariski_and_residueField`
-/

public section

namespace PrimeSpectrum

/-- Let `A` be a commutative ring with identity, and let `Spec A` be its prime spectrum.

* The points of `Spec A` are exactly the (proper) prime ideals of `A`.
* The closed sets of the Zariski topology on `Spec A` are exactly the sets
  `V(I) = {p | I ⊆ p}`, for `I` an ideal of `A`.
* The principal opens `D(g) = {p | g ∉ p}`, for `g` in `A`, form a basis of this topology.
* For each `g` in `A`, contraction of primes along `A → A[1/g]` is a homeomorphism from
  `Spec A[1/g]` onto `D(g)` with the subspace topology.
* For each prime `p` of `A`, the maximal ideal of the local ring `A_p` is `p A_p`, so that the
  residue field of `A` at `p` is `κ(p) = A_p / p A_p`. It is isomorphic, as an `A`-algebra, to the
  fraction field of the domain `A / p`.
* If `A` is the zero ring, then `Spec A` is empty.

Source: [The Stacks project authors, *The Stacks Project* (Section 10.17, Definitions 10.17.1 and
10.17.3 and Lemma 10.17.2, tag 00DY; Lemma 10.17.6, tag 00E4; Section 10.3, items (65), (66), (69)
and (70), tag 00AR)][stacks-project] (not read; unverified). -/
theorem zariski_and_residueField (A : Type*) [CommRing A] :
    Set.BijOn (asIdeal : PrimeSpectrum A → Ideal A) Set.univ {I | I.IsPrime} ∧
    (∀ Z : Set (PrimeSpectrum A), IsClosed Z ↔ ∃ I : Ideal A, Z = {p | I ≤ p.asIdeal}) ∧
    TopologicalSpace.IsTopologicalBasis
      (Set.range fun g : A ↦ {p : PrimeSpectrum A | g ∉ p.asIdeal}) ∧
    (∀ g : A, ∃ e : PrimeSpectrum (Localization.Away g) ≃ₜ {p : PrimeSpectrum A | g ∉ p.asIdeal},
      ∀ q, (e q).1.asIdeal = q.asIdeal.comap (algebraMap A (Localization.Away g))) ∧
    (∀ p : PrimeSpectrum A,
      IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal) =
          p.asIdeal.map (algebraMap A (Localization.AtPrime p.asIdeal)) ∧
        Nonempty (p.asIdeal.ResidueField ≃ₐ[A] FractionRing (A ⧸ p.asIdeal))) ∧
    (Subsingleton A → IsEmpty (PrimeSpectrum A)) := by
  refine ⟨⟨fun p _ ↦ p.isPrime, fun p _ q _ h ↦ PrimeSpectrum.ext h,
    fun I hI ↦ ⟨⟨I, hI⟩, trivial, rfl⟩⟩, isClosed_iff_zeroLocus_ideal,
    isTopologicalBasis_basic_opens, fun g ↦ ?_, fun p ↦ ⟨?_, ⟨?_⟩⟩, fun _ ↦ inferInstance⟩
  · exact ⟨(localization_away_isOpenEmbedding (Localization.Away g) g).toHomeomorph.trans
      (.setCongr (localization_away_comap_range (Localization.Away g) g)), fun _ ↦ rfl⟩
  · exact (Localization.AtPrime.map_eq_maximalIdeal (I := p.asIdeal)).symm
  · exact ((FractionRing.algEquiv (A ⧸ p.asIdeal) p.asIdeal.ResidueField).restrictScalars A).symm

end PrimeSpectrum
