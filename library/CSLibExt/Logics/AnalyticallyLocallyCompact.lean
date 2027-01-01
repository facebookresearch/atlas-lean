/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.SecondOrderArithmetic
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Compact

/-!
# Analytically locally compact spaces
-/

@[expose] public section

namespace Cslib.Logic.SecondOrderArithmetic

open TopologicalSpace

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A topological space with sequences `β` and `K` is analytically locally compact when
`β` is an open basis containing the empty set, each `K i` is compact, and each `β i` is a
union of members of `K`. In addition, one parameter-free formula of second-order arithmetic
must define, for all `i` and `j`, whether the basic opens indexed by the set bits of `j`
cover `K i`. The least significant bit has index zero. The only allowed free variables are the
two number inputs. Bound set variables range over all subsets of the natural numbers.

Source: O. Kudinov and V. Selivanov, "First Order Theories of Some Lattices of Open Sets",
Logical Methods in Computer Science 13(3), paper 16 (2017), doi:10.23638/LMCS-13(3:16)2017,
arXiv:1705.04564v3, Section 3.1, p. 7 (not read; unverified). -/
def IsAnalyticallyLocallyCompact (β K : ℕ → Set X) : Prop :=
  IsTopologicalBasis (Set.range β) ∧ ∅ ∈ Set.range β ∧
    (∀ i, IsCompact (K i)) ∧
    (∀ i, ∃ I : Set ℕ, β i = ⋃ k ∈ I, K k) ∧
    ∃ q : Bool, ∃ φ : Formula 2 0 q, ∀ i j : ℕ,
      (K i ⊆ ⋃ k ∈ j.bitIndices.toFinset, β k) ↔ φ.Realize ![i, j] Fin.elim0

/-- For sequences on any topological space, analytic local compactness is equivalent to
an open basis containing the empty set and compact decompositions expressed by unions, the
finite subcover condition for each compact member, and one formula defining the pointwise
cover test in terms of `Nat.testBit`. -/
theorem isAnalyticallyLocallyCompact_iff (β K : ℕ → Set X) :
    IsAnalyticallyLocallyCompact β K ↔
      (∀ i, IsOpen (β i)) ∧
      (∀ U, IsOpen U → ∃ I : Set ℕ, U = ⋃ i ∈ I, β i) ∧
      (∃ i, β i = ∅) ∧
      (∀ i, ∀ {ι : Type u} (U : ι → Set X), (∀ k, IsOpen (U k)) →
        K i ⊆ ⋃ k, U k → ∃ t : Finset ι, K i ⊆ ⋃ k ∈ t, U k) ∧
      (∀ i, ∃ I : Set ℕ, β i = ⋃ k ∈ I, K k) ∧
      ∃ q : Bool, ∃ φ : Formula 2 0 q, ∀ i j : ℕ,
        (∀ x ∈ K i, ∃ k, j.testBit k = true ∧ x ∈ β k) ↔ φ.Realize ![i, j] Fin.elim0 := by
  have hb : IsTopologicalBasis (Set.range β) ↔
      (∀ i, IsOpen (β i)) ∧ (∀ U, IsOpen U → ∃ I : Set ℕ, U = ⋃ i ∈ I, β i) := by
    constructor
    · intro h
      refine ⟨fun i => h.isOpen (Set.mem_range_self i), fun U hU => ?_⟩
      obtain ⟨S, hS, hUS⟩ := h.open_eq_sUnion hU
      exact ⟨β ⁻¹' S, by rw [← Set.sUnion_image, Set.image_preimage_eq_of_subset hS, hUS]⟩
    · rintro ⟨ho, hu⟩
      apply isTopologicalBasis_of_isOpen_of_nhds
      · rintro _ ⟨i, rfl⟩
        exact ho i
      · intro x U hx hU
        obtain ⟨I, rfl⟩ := hu U hU
        obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
        exact ⟨β i, Set.mem_range_self i, hxi, Set.subset_iUnion₂ (s := fun i _ => β i) i hi⟩
  simp only [IsAnalyticallyLocallyCompact, hb, and_assoc, Set.mem_range,
    isCompact_iff_finite_subcover, Set.subset_def, Set.mem_iUnion, exists_prop,
    List.mem_toFinset, Nat.mem_bitIndices]

end Cslib.Logic.SecondOrderArithmetic
