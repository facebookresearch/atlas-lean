/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FinitelyUndecidable
public import CSLibExt.Computability.Decidability.Undecidable

/-!
# Hereditary undecidability of sentence fragments

Nies calls a set `U` of sentences hereditarily undecidable if every set between the valid
members of `U` and `U` is undecidable. The intermediate set need not be deductively closed.
Machines use the existing finite-alphabet sentence codes; their outputs on noncodes are
irrelevant. The equivalent criterion is that no recursive set separates the codes of the valid
members of `U` from the codes of sentences outside `U`. This is Nies’s sentence-fragment notion;
it does not formalize Willard’s distinct notion based on uniform interpretability.

Source: A. Nies, *Undecidable fragments of elementary theories*, Algebra Universalis 35
(1996), §1, pp. 10–11: definition and recursion-theoretic fact (2) on p. 10; the
inseparability equivalence on p. 11.
-/

@[expose] public section

namespace Cslib.Logic.SentenceFragments

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory Cslib.Decidability

/-- Two sets of numbers are recursively inseparable if they are disjoint and no total
machine decides a set containing the first and disjoint from the second. -/
def RecursivelyInseparable (P N : Set ℕ) : Prop :=
  Disjoint P N ∧ ∀ R : Set ℕ, TM2Decidable (· ∈ R) → P ⊆ R → ¬ Disjoint N R

/-- Computable maps preserving both sides carry inseparability forward. The target pair
must itself be disjoint; injectivity of the map is not needed. -/
theorem RecursivelyInseparable.map {P N P' N' : Set ℕ} (h : RecursivelyInseparable P N)
    {f : ℕ → ℕ} (hf : Computable f) (hp : Set.MapsTo f P P') (hn : Set.MapsTo f N N')
    (hd : Disjoint P' N') : RecursivelyInseparable P' N' := by
  refine ⟨hd, fun R hR hP hN ↦ ?_⟩
  apply h.2 (f ⁻¹' R) (tm2Decidable_of_manyOneReducible (ManyOneReducible.mk (· ∈ R) hf) hR)
    (fun _ hx ↦ hP (hp hx))
  exact Set.disjoint_left.mpr fun _ hx hr ↦ Set.disjoint_left.mp hN (hn hx) hr

/-- A set `P` of numbers and its complement are recursively inseparable if and only if membership
in `P` is undecidable. -/
theorem inseparable_compl_iff (P : Set ℕ) :
    RecursivelyInseparable P Pᶜ ↔ ¬ TM2Decidable (· ∈ P) := by
  constructor
  · intro h hd
    exact h.2 P hd Set.Subset.rfl (Set.disjoint_left.mpr fun _ hn hp ↦ hn hp)
  · intro h
    refine ⟨Set.disjoint_left.mpr (fun _ hp hn ↦ hn hp), fun R hR hp hn ↦ ?_⟩
    have hrp : R ⊆ P := by
      intro n hnR
      by_contra hnP
      exact Set.disjoint_left.mp hn hnP hnR
    exact h (Set.Subset.antisymm hp hrp ▸ hR)

variable {L : Language} (A : FiniteAlphabet L)

/-- A machine for membership in an arbitrary sentence set, with no requirement of closure
under logical consequence and no restriction on its values outside the sentence codes. -/
def DecidesSentenceSet (X : L.Theory) : Prop :=
  ∃ R : Set ℕ, TM2Decidable (· ∈ R) ∧ ∀ φ, A.codeSentence φ ∈ R ↔ φ ∈ X

/-- In Nies's sense (§1, p. 10), a set `U` of sentences is hereditarily undecidable if every
sentence set `X` with `Valid ∩ U ⊆ X ⊆ U` is undecidable. Here `Valid` means validity in all
nonempty structures, and decidability is with respect to the fixed finite-alphabet sentence
coding. -/
def HereditarilyUndecidable (U : L.Theory) : Prop :=
  ∀ X : L.Theory, (∅ : L.Theory).consequences ∩ U ⊆ X → X ⊆ U → ¬ DecidesSentenceSet A X

/-- A sentence fragment is hereditarily undecidable precisely when the codes that must be
accepted and the sentence codes that must be rejected are recursively inseparable. -/
theorem hereditary_iff_inseparable (U : L.Theory) : HereditarilyUndecidable A U ↔
    RecursivelyInseparable (A.codeSentence '' ((∅ : L.Theory).consequences ∩ U))
      (A.codeSentence '' Uᶜ) := by
  constructor
  · intro h
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, he⟩
      exact hψ (A.codeSentence_injective he ▸ hφ.2)
    · intro R hr hpos hneg
      let X := A.codeSentence ⁻¹' R
      apply h X (fun φ hφ ↦ hpos ⟨φ, hφ, rfl⟩) ?_ ⟨R, hr, fun _ ↦ Iff.rfl⟩
      intro φ hφ
      by_contra hout
      exact Set.disjoint_left.mp hneg ⟨φ, hout, rfl⟩ hφ
  · rintro h X hlo hup ⟨R, hR, hRX⟩
    apply h.2 R hR ?_ (Set.disjoint_left.mpr ?_)
    · rintro _ ⟨φ, hφ, rfl⟩
      exact (hRX φ).mpr (hlo hφ)
    · rintro _ ⟨φ, hφ, rfl⟩ hr
      exact hφ (hup ((hRX φ).mp hr))

/-- A **hereditarily undecidable** fragment `U` is itself undecidable: take `X = U` in the
definition. -/
theorem HereditarilyUndecidable.undecidable {U : L.Theory} (h : HereditarilyUndecidable A U) :
    ¬ DecidesSentenceSet A U := h U Set.inter_subset_right Set.Subset.rfl

end Cslib.Logic.SentenceFragments
