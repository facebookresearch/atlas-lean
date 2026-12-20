/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat

/-!
# Tests for INCOMPLETE PERFECT PHYLOGENY HAPLOTYPING NP-completeness

Tests covered in this file:
1. Exact signature of `incompletePerfectPhylogenyHaplotyping_npComplete` (NP membership and
   polynomial-time many-one reduction from every problem in NP).
2. A polynomial-time reduction from `monotoneThreeSatDec` accepts a satisfiable monotone 3-SAT
   instance and the degenerate empty formula `(0, [])` (no clauses), and rejects an unsatisfiable
   monotone 3-SAT instance, a mixed-polarity non-well-formed instance, and a malformed bitstring.
3. Direct decision checks on degenerate IPPH encodings: zero sites with one empty genotype row
   `(0, [[]])` is accepted, zero genotype rows `(1, [])` is rejected, and an out-of-range entry
   `(1, [[4]])` is rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping
open MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat

-- 1. Exact signature of `incompletePerfectPhylogenyHaplotyping_npComplete`.
example :
    incompletePerfectPhylogenyHaplotypingDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L incompletePerfectPhylogenyHaplotypingDec :=
  incompletePerfectPhylogenyHaplotyping_npComplete

-- 2. Reduction from `monotoneThreeSatDec` on satisfiable, empty, unsatisfiable, mixed, and
-- malformed inputs.
example : ∃ f : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      incompletePerfectPhylogenyHaplotypingDec
        (f (bitEncode ((2, [[(0, true), (0, true), (1, true)]]) : MonotoneThreeSatInstance))) =
          true ∧
      incompletePerfectPhylogenyHaplotypingDec
        (f (bitEncode ((0, []) : MonotoneThreeSatInstance))) = true ∧
      incompletePerfectPhylogenyHaplotypingDec
        (f (bitEncode ((1, [[(0, true), (0, true), (0, true)],
          [(0, false), (0, false), (0, false)]]) : MonotoneThreeSatInstance))) = false ∧
      incompletePerfectPhylogenyHaplotypingDec
        (f (bitEncode ((1, [[(0, true), (0, false), (0, true)]]) : MonotoneThreeSatInstance))) =
          false ∧
      incompletePerfectPhylogenyHaplotypingDec (f [true]) = false := by
  obtain ⟨f, hf, hdec⟩ := incompletePerfectPhylogenyHaplotyping_npComplete.2
    monotoneThreeSatDec monotoneThreeSat_npComplete.1
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hdec]
    simp only [monotoneThreeSatDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨?_, [true, false], by simp, ?_⟩
    · intro C hC
      simp only [List.mem_singleton] at hC
      subst hC
      refine ⟨rfl, ?_, Or.inl ?_⟩ <;> intro l hl <;> simp at hl <;> rcases hl with rfl | rfl <;> simp
    · intro C hC
      simp only [List.mem_singleton] at hC
      subst hC
      exact ⟨(0, true), by simp, by simp⟩
  · rw [← hdec]
    simp only [monotoneThreeSatDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨by intro C hC; simp at hC, [], rfl, by intro C hC; simp at hC⟩
  · rw [← hdec]
    simp only [monotoneThreeSatDec, bitDecode_bitEncode, decide_eq_false_iff_not]
    rintro ⟨_, assign, _, hsat⟩
    obtain ⟨l1, hl1, hv1⟩ := hsat [(0, true), (0, true), (0, true)] (by simp)
    obtain ⟨l2, hl2, hv2⟩ := hsat [(0, false), (0, false), (0, false)] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl1 hl2
    rcases hl1 with rfl | rfl | rfl <;> rcases hl2 with rfl | rfl | rfl <;> simp_all
  · rw [← hdec]
    simp only [monotoneThreeSatDec, bitDecode_bitEncode, decide_eq_false_iff_not]
    rintro ⟨hwf, _⟩
    have hcl := (hwf [(0, true), (0, false), (0, true)] (by simp)).2.2
    rcases hcl with hp | hn
    · have := hp (0, false) (by simp); simp at this
    · have := hn (0, true) (by simp); simp at this
  · rw [← hdec]
    have hnone : bitDecode (α := MonotoneThreeSatInstance) [true] = none := by decide
    simp [monotoneThreeSatDec, hnone]

-- 3. Direct decision checks on degenerate IPPH instances.
example :
    incompletePerfectPhylogenyHaplotypingDec
      (bitEncode ((0, [[]]) : IncompletePerfectPhylogenyHaplotypingInstance)) = true := by
  simp only [incompletePerfectPhylogenyHaplotypingDec, bitDecode_bitEncode, decide_eq_true_eq]
  obtain ⟨T, hT⟩ := (Cslib.Bioinformatics.Phylogenetics.Splits.exists_perfectPhylogeny_iff
    (X := Fin 1 × Bool) (ι := Fin 0) (M := fun _ => Fin.elim0) (by decide)).mpr
      (fun j₁ _ => Fin.elim0 j₁)
  refine ⟨⟨by decide, fun g hg => ?_⟩, fun _ => [], fun _ => Fin.elim0, fun j => ⟨?_, ?_⟩, T, hT⟩
  · simp only [List.mem_singleton] at hg; subst hg; exact ⟨rfl, by simp⟩
  · fin_cases j; exact ⟨rfl, by simp, fun _ hk => by simp at hk⟩
  · exact fun k => Fin.elim0 k

example :
    incompletePerfectPhylogenyHaplotypingDec
      (bitEncode ((1, []) : IncompletePerfectPhylogenyHaplotypingInstance)) = false := by
  simp [incompletePerfectPhylogenyHaplotypingDec, bitDecode_bitEncode,
    MetaMathlibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping.WellFormed]

example :
    incompletePerfectPhylogenyHaplotypingDec
      (bitEncode ((1, [[4]]) : IncompletePerfectPhylogenyHaplotypingInstance)) = false := by
  simp only [incompletePerfectPhylogenyHaplotypingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hwf, _⟩
  have := (hwf.2 [4] (by simp)).2 4 (by simp)
  omega

end CSLibExtTest.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping
