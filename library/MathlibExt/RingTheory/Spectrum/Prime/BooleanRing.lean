/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Connected.Separation

/-!
# Suprema-preserving maps out of complete Boolean rings

Let `R` and `S` be Boolean rings and suppose every subset of `R` has a least upper bound (for the
Boolean algebra order). A ring homomorphism `φ : R →+* S` preserves all existing least upper bounds
if and only if the induced map `PrimeSpectrum.comap φ` of prime spectra is open. Completeness is
needed only on the source ring `R`. Under Stone duality this says that complete homomorphisms out of
a complete Boolean algebra correspond to open continuous maps of Stone spaces.

## Main declarations

* `BooleanRing.isLUB_map_iff_isOpenMap_comap`
-/

@[expose] public section

open scoped BooleanAlgebraOfBooleanRing

namespace BooleanRing

private lemma boolean_basicOpen_subset_iff {R : Type*} [BooleanRing R] (a b : R) :
    (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) ⊆ PrimeSpectrum.basicOpen b ↔
      a ≤ b := by
  change PrimeSpectrum.basicOpen a ≤ PrimeSpectrum.basicOpen b ↔ a ≤ b
  constructor
  · intro hab
    apply inf_eq_left.mp
    change a * b = a
    exact PrimeSpectrum.basicOpen_injOn_isIdempotentElem
      (BooleanRing.isIdempotentElem (a * b)) (BooleanRing.isIdempotentElem a)
      ((PrimeSpectrum.basicOpen_mul a b).trans (inf_eq_left.mpr hab))
  · intro hab
    have he : a * b = a := inf_eq_left.mpr hab
    simpa only [he] using PrimeSpectrum.basicOpen_mul_le_right a b

private lemma boolean_map_le_iff {R S : Type*} [BooleanRing R] [BooleanRing S]
    (φ : R →+* S) (a : R) (b : S) :
    φ a ≤ b ↔ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) ⊆
      ((PrimeSpectrum.comap φ) ''
        (PrimeSpectrum.basicOpen bᶜ : Set (PrimeSpectrum S)))ᶜ := by
  rw [← boolean_basicOpen_subset_iff]
  change (PrimeSpectrum.comap φ) ⁻¹'
    (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) ⊆ PrimeSpectrum.basicOpen b ↔ _
  have hb : bᶜ = 1 - b := (BooleanRing.sub_eq_add 1 b).symm
  rw [Set.subset_compl_comm, Set.image_subset_iff, Set.preimage_compl, hb,
    ← PrimeSpectrum.zeroLocus_eq_basicOpen_of_isIdempotentElem b (BooleanRing.isIdempotentElem b),
    PrimeSpectrum.basicOpen_eq_zeroLocus_compl b, Set.subset_compl_comm]

/-- If every subset of the Boolean ring `R` has a least upper bound, a ring homomorphism
`φ : R →+* S` to a Boolean ring preserves least upper bounds if and only if the induced map of prime
spectra is open. No completeness is assumed on `S`. -/
theorem isLUB_map_iff_isOpenMap_comap
    {R : Type*} {S : Type*} [BooleanRing R] [BooleanRing S]
    (hR : ∀ s : Set R, ∃ a : R, IsLUB s a)
    (φ : R →+* S) :
    (∀ (s : Set R) (a : R), IsLUB s a → IsLUB (φ '' s) (φ a)) ↔
      IsOpenMap (PrimeSpectrum.comap φ) := by
  classical
  have hclopen (a : R) : IsClopen (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨a, BooleanRing.isIdempotentElem a, rfl⟩
  have : ZeroDimensionalSpace (PrimeSpectrum R) :=
    .of_isTopologicalBasis (Set.forall_mem_range.mpr hclopen)
      PrimeSpectrum.isTopologicalBasis_basic_opens
  constructor
  · intro hpres
    apply PrimeSpectrum.isTopologicalBasis_basic_opens.isOpenMap_iff.mpr
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := hR {r | φ r ≤ bᶜ}
    have ha' : φ a ≤ bᶜ := (hpres _ _ ha).2 (by
      rintro _ ⟨r, hr, rfl⟩
      exact hr)
    have hsub : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) ⊆
        ((PrimeSpectrum.comap φ) ''
          (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum S)))ᶜ := by
      simpa only [compl_compl] using (boolean_map_le_iff φ a bᶜ).mp ha'
    have hclosed : IsClosed ((PrimeSpectrum.comap φ) ''
        (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum S))) :=
      ((PrimeSpectrum.isCompact_basicOpen b).image (PrimeSpectrum.continuous_comap φ)).isClosed
    have heq : ((PrimeSpectrum.comap φ) ''
        (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum S)))ᶜ =
          (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) := by
      apply Set.Subset.antisymm ?_ hsub
      intro p hp
      obtain ⟨U, ⟨r, rfl⟩, hpr, hr⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
          hp hclosed.isOpen_compl
      have hmem : r ∈ {r | φ r ≤ bᶜ} :=
        (boolean_map_le_iff φ r bᶜ).mpr (by simpa only [compl_compl] using hr)
      exact (boolean_basicOpen_subset_iff r a).mpr (ha.1 hmem) hpr
    have hopen : IsOpen (((PrimeSpectrum.comap φ) ''
        (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum S)))ᶜ)ᶜ := by
      rw [heq]
      exact (hclopen a).isClosed.isOpen_compl
    simpa only [compl_compl] using hopen
  · intro hopen s a ha
    refine ⟨?_, ?_⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact OrderHomClass.monotone φ.asBoolAlg (ha.1 hr)
    · intro b hb
      have hcl : IsClopen ((PrimeSpectrum.comap φ) ''
          (PrimeSpectrum.basicOpen bᶜ : Set (PrimeSpectrum S))) :=
        ⟨((PrimeSpectrum.isCompact_basicOpen bᶜ).image
          (PrimeSpectrum.continuous_comap φ)).isClosed,
          hopen _ PrimeSpectrum.isOpen_basicOpen⟩
      obtain ⟨c, hc, heq⟩ := PrimeSpectrum.isClopen_iff.mp hcl.compl
      have hrel (r : R) : φ r ≤ b ↔ r ≤ c := by
        rw [boolean_map_le_iff, heq, boolean_basicOpen_subset_iff]
      exact (hrel a).mpr (ha.2 (fun r hr => (hrel r).mp (hb ⟨r, hr, rfl⟩)))

end BooleanRing
