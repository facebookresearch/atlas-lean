/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.SignalStrengtheningSignalStrengtheningProperties

/-!
# Tests for the strengthening calculus

`DomainsTest.Economics.SignalStrengtheningSignalStrengtheningProperties.cell` and
`DomainsTest.Economics.SignalStrengtheningSignalStrengtheningProperties.revealing` construct
the two-state partition into state fibers.
`DomainsTest.Economics.SignalStrengtheningSignalStrengtheningProperties.refines` compares
partitions by containment of realizations.
`DomainsTest.Economics.SignalStrengtheningSignalStrengtheningProperties.avoidsCell` excludes
partitions containing the full `false` state fiber.
`DomainsTest.Economics.SignalStrengtheningSignalStrengtheningProperties.intermediate` adds
the trivial-to-revealing pair to the strengthening of that relation.

## Main results

`DomainsTest.Economics.SignalStrengtheningSignalStrengtheningProperties.revealing_ne_trivial`
checks that the revealing partition differs from the trivial partition. The examples exercise
containment, idempotence, monotonicity from equality to refinement, and the sandwich property
for a relation strictly between a strengthening and its original relation. The private lemmas
`DomainsTest.Economics.SignalStrengtheningSignalStrengtheningProperties.trivial_avoidsCell`
and
`DomainsTest.Economics.SignalStrengtheningSignalStrengtheningProperties.trivial_not_strengthened`
establish the concrete witnesses, and
`DomainsTest.Economics.SignalStrengtheningSignalStrengtheningProperties.intermediate_sandwich`
establishes both inclusions. The examples check strictness at both endpoints, a failed equality
comparison, and refinement in both directions between the concrete partitions.

## References

* B. Brooks, A. Frankel and E. Kamenica, *Comparisons of signals*,
  American Economic Review 114(9) (2024), 2981–3006,
  https://doi.org/10.1257/aer.20230430: Section I (signals, realizations,
  the join), Section IV (strengthening and its properties (i)–(iii)) and
  Lemma 1.
-/

namespace DomainsTest.Economics.SignalStrengtheningSignalStrengtheningProperties

open Domains.Economics.SignalStrengthening
open MathlibExt.Economics.SignalStrengtheningWanted

private def cell (ω : Bool) : Set (Bool × ℝ) :=
  {x | x.1 = ω ∧ x.2 ∈ Set.Icc (0 : ℝ) 1}

private noncomputable def revealing : Signal Bool where
  realizations := Finset.univ.image cell
  nonempty := ⟨cell false, Finset.mem_image.mpr ⟨false, Finset.mem_univ _, rfl⟩⟩
  mem_subset := by
    rintro s hs x hx
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨Set.mem_univ _, hx.2⟩
  mem_nonempty := by
    intro s hs
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨(ω, 0), rfl, le_rfl, zero_le_one⟩
  mem_measurable := by
    intro s hs ω
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    change MeasureTheory.NullMeasurableSet
      {x : ℝ | ω = a ∧ x ∈ Set.Icc (0 : ℝ) 1} MeasureTheory.volume
    by_cases h : ω = a
    · simpa only [h, true_and, Set.ofPred_mem_eq] using measurableSet_Icc.nullMeasurableSet
    · simpa only [h, false_and, Set.ofPred_false] using
        (MeasureTheory.nullMeasurableSet_empty :
          MeasureTheory.NullMeasurableSet (∅ : Set ℝ) MeasureTheory.volume)
  pairwise_disjoint := by
    intro s hs t ht hne
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht
    rw [Set.disjoint_left]
    intro x hx hy
    exact hne (congrArg cell (hx.1.symm.trans hy.1))
  covers := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs, hx⟩
      obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨Set.mem_univ _, hx.2⟩
    · intro hx
      exact ⟨cell x.1, Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, rfl⟩,
        rfl, hx.2⟩

private def refines (π π' : Signal Bool) : Prop :=
  ∀ s ∈ π.realizations, ∃ t ∈ π'.realizations, s ⊆ t

private theorem revealing_ne_trivial : revealing ≠ Signal.trivial Bool := by
  classical
  intro h
  have hm : Set.univ ×ˢ Set.Icc (0 : ℝ) 1 ∈ revealing.realizations := by
    rw [h]
    exact Finset.mem_singleton_self _
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
  have hx : (!a, (0 : ℝ)) ∈ cell a := by
    rw [ha]
    exact ⟨Set.mem_univ _, le_rfl, zero_le_one⟩
  cases a <;> simp [cell] at hx

example : refines revealing (Signal.trivial Bool) := by
  intro s hs
  exact ⟨_, Finset.mem_singleton_self _, revealing.mem_subset s hs⟩

example : ¬ refines (Signal.trivial Bool) revealing := by
  classical
  intro h
  obtain ⟨t, ht, hsub⟩ := h _ (Finset.mem_singleton_self _)
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
  have hx : (!a, (0 : ℝ)) ∈ cell a :=
    hsub ⟨Set.mem_univ _, le_rfl, zero_le_one⟩
  cases a <;> simp [cell] at hx

example (π π' : Signal Bool) (h : strengthening Bool Eq π π') : π = π' :=
  (signalStrengthening_properties Bool Eq refines refines).1 π π' h

example : ¬ strengthening Bool Eq revealing (Signal.trivial Bool) := by
  intro h
  exact revealing_ne_trivial
    ((signalStrengthening_properties Bool Eq refines refines).1 _ _ h)

example (π π' : Signal Bool) :
    strengthening Bool (strengthening Bool Eq) π π' ↔ strengthening Bool Eq π π' := by
  rw [(signalStrengthening_properties Bool Eq refines refines).2.1]

example (π π' : Signal Bool) (h : strengthening Bool Eq π π') :
    strengthening Bool refines π π' := by
  apply (signalStrengthening_properties Bool Eq refines refines).2.2.1 _ π π' h
  rintro σ τ rfl s hs
  exact ⟨s, hs, Set.Subset.rfl⟩

private def avoidsCell (π _ : Signal Bool) : Prop :=
  cell false ∉ π.realizations

private def intermediate (π π' : Signal Bool) : Prop :=
  strengthening Bool avoidsCell π π' ∨
    (π = Signal.trivial Bool ∧ π' = revealing)

private theorem trivial_avoidsCell (π' : Signal Bool) :
    avoidsCell (Signal.trivial Bool) π' := by
  intro h
  have heq : cell false = Set.univ ×ˢ Set.Icc (0 : ℝ) 1 :=
    Finset.mem_singleton.mp h
  have hx : (true, (0 : ℝ)) ∈ cell false := by
    rw [heq]
    exact ⟨Set.mem_univ _, le_rfl, zero_le_one⟩
  simp [cell] at hx

private theorem trivial_not_strengthened (π' : Signal Bool) :
    ¬ strengthening Bool avoidsCell (Signal.trivial Bool) π' := by
  classical
  intro h
  have hc : cell false ∈ revealing.realizations :=
    Finset.mem_image.mpr ⟨false, Finset.mem_univ _, rfl⟩
  apply h revealing
  change cell false ∈ joinRealizations Bool (Signal.trivial Bool) revealing
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨(Set.univ ×ˢ Set.Icc (0 : ℝ) 1, cell false),
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hc⟩,
      Set.inter_eq_right.mpr (revealing.mem_subset _ hc)⟩,
    revealing.mem_nonempty _ hc⟩

private theorem intermediate_sandwich :
    (∀ π π', strengthening Bool avoidsCell π π' → intermediate π π') ∧
      (∀ π π', intermediate π π' → avoidsCell π π') := by
  constructor
  · intro π π' h
    exact Or.inl h
  · intro π π' h
    rcases h with h | ⟨rfl, rfl⟩
    · exact (signalStrengthening_properties Bool avoidsCell refines avoidsCell).1 π π' h
    · exact trivial_avoidsCell revealing

example : intermediate (Signal.trivial Bool) revealing ∧
    ¬ strengthening Bool avoidsCell (Signal.trivial Bool) revealing := by
  exact ⟨Or.inr ⟨rfl, rfl⟩, trivial_not_strengthened revealing⟩

example : avoidsCell (Signal.trivial Bool) (Signal.trivial Bool) ∧
    ¬ intermediate (Signal.trivial Bool) (Signal.trivial Bool) := by
  refine ⟨trivial_avoidsCell _, ?_⟩
  rintro (h | ⟨_, h⟩)
  · exact trivial_not_strengthened _ h
  · exact revealing_ne_trivial h.symm

example : strengthening Bool intermediate = strengthening Bool avoidsCell := by
  exact (signalStrengthening_properties Bool intermediate refines avoidsCell).2.2.2
    intermediate_sandwich

end DomainsTest.Economics.SignalStrengtheningSignalStrengtheningProperties
