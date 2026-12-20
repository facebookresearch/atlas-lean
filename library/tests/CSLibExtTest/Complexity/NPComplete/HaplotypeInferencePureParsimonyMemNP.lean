/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HaplotypeInferencePureParsimonyMemNP

/-!
# HAPLOTYPE INFERENCE BY PURE PARSIMONY NP membership tests

The tests decide two genotypes on three sites that need three different haplotypes, with the
bound `3` (a yes-instance) and with the bound `2` (a no-instance); an instance with many sites and
no genotype, which the empty set of haplotypes solves; a genotype with the symbol `3`, which is
malformed; and one instance whose bound `2` is written in two ways, `[false]` and
`[false, true]`, which the binary decoder both reads as `2`. They then extract the verifier that
NP membership provides and check its answers on the yes-instance and the no-instance; that last
test follows the verifier-extraction test of
`CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.HaplotypeInferencePureParsimonyMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HaplotypeInferencePureParsimony

-- The genotype `210` is explained only by `110` and `010`, and `012` only by `010` and `011`.
private abbrev yes : HaplotypeInferencePureParsimonyInstance := (3, [[2, 1, 0], [0, 1, 2]], 3)

private theorem yes_accepted :
    haplotypeInferencePureParsimonyDec (bitEncode yes) = true := by
  simp only [haplotypeInferencePureParsimonyDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed yes; decide,
    {fun k => decide (k.val ≠ 2), fun k => decide (k.val = 1), fun k => decide (1 ≤ k.val)},
    by decide, ?_⟩
  unfold Explains yes
  decide

-- The same genotypes with the bound `2`: `110`, `010` and `011` are all needed.
private abbrev no : HaplotypeInferencePureParsimonyInstance := (3, [[2, 1, 0], [0, 1, 2]], 2)

private theorem no_rejected :
    haplotypeInferencePureParsimonyDec (bitEncode no) = false := by
  simp only [haplotypeInferencePureParsimonyDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, H, hcard, hexp⟩
  obtain ⟨h₁, h₁H, h₂, h₂H, e₁⟩ := hexp [2, 1, 0] (by simp)
  obtain ⟨h₃, h₃H, h₄, h₄H, e₂⟩ := hexp [0, 1, 2] (by simp)
  have d₀ : h₁ 0 ≠ h₂ 0 := (e₁ 0).2.2 rfl
  have z₂ : h₁ 2 = false ∧ h₂ 2 = false := (e₁ 2).1 rfl
  have d₂ : h₃ 2 ≠ h₄ 2 := (e₂ 2).2.2 rfl
  obtain ⟨h, hH, hh⟩ : ∃ h ∈ H, h 2 = true := by
    cases h3 : h₃ 2
    · exact ⟨h₄, h₄H, by rw [h3] at d₂; simpa using d₂.symm⟩
    · exact ⟨h₃, h₃H, h3⟩
  have n₁ : h ≠ h₁ := fun e => by simp [e, z₂.1] at hh
  have n₂ : h ≠ h₂ := fun e => by simp [e, z₂.2] at hh
  have n₁₂ : h₁ ≠ h₂ := fun e => d₀ (by rw [e])
  have := Finset.two_lt_card.mpr ⟨h, hH, h₁, h₁H, h₂, h₂H, n₁, n₂, n₁₂⟩
  change H.card ≤ 2 at hcard
  omega

-- Many sites and no genotype: the empty set of haplotypes explains every genotype.
example : haplotypeInferencePureParsimonyDec
    (bitEncode ((1000, [], 0) : HaplotypeInferencePureParsimonyInstance)) = true := by
  simp only [haplotypeInferencePureParsimonyDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], ∅, by simp, by simp⟩

-- A genotype with the symbol `3` is malformed, whatever the bound.
example : haplotypeInferencePureParsimonyDec
    (bitEncode ((2, [[3, 0]], 5) : HaplotypeInferencePureParsimonyInstance)) = false := by
  simp only [haplotypeInferencePureParsimonyDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact absurd ((hw [3, 0] (by simp)).2 3 (by simp)) (by decide)

-- The genotype `221` on three sites, with the bound `2` written as `[false]` or as
-- `[false, true]`: both read as `2`, and the haplotypes `101` and `011` explain the genotype.
private def boundShort : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++ (delimit (bitEncode [[2, 2, 1]]) ++ [false])

private def boundLong : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++ (delimit (bitEncode [[2, 2, 1]]) ++ [false, true])

private theorem threeSites_accepted :
    haplotypeInferencePureParsimonyDec (bitEncode ((3, [[2, 2, 1]], 2) :
      HaplotypeInferencePureParsimonyInstance)) = true := by
  simp only [haplotypeInferencePureParsimonyDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide,
    {fun k => decide (k.val ≠ 1), fun k => decide (k.val ≠ 0)}, by decide, ?_⟩
  unfold Explains
  decide

example : haplotypeInferencePureParsimonyDec boundShort = true := by
  have hd : bitDecode (α := HaplotypeInferencePureParsimonyInstance) boundShort =
      some (3, [[2, 2, 1]], 2) := by
    decide
  have he : bitDecode (α := HaplotypeInferencePureParsimonyInstance)
      (bitEncode ((3, [[2, 2, 1]], 2) : HaplotypeInferencePureParsimonyInstance)) =
      some (3, [[2, 2, 1]], 2) := bitDecode_bitEncode _
  have h := threeSites_accepted
  simp only [haplotypeInferencePureParsimonyDec, he] at h
  simpa only [haplotypeInferencePureParsimonyDec, hd] using h

example : haplotypeInferencePureParsimonyDec boundLong = true := by
  have hd : bitDecode (α := HaplotypeInferencePureParsimonyInstance) boundLong =
      some (3, [[2, 2, 1]], 2) := by
    decide
  have he : bitDecode (α := HaplotypeInferencePureParsimonyInstance)
      (bitEncode ((3, [[2, 2, 1]], 2) : HaplotypeInferencePureParsimonyInstance)) =
      some (3, [[2, 2, 1]], 2) := bitDecode_bitEncode _
  have h := threeSites_accepted
  simp only [haplotypeInferencePureParsimonyDec, he] at h
  simpa only [haplotypeInferencePureParsimonyDec, hd] using h

-- The verifier that NP membership provides accepts a short certificate for the yes-instance and
-- rejects every short certificate for the no-instance.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yes).length ∧ R (bitEncode yes, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode no).length →
      R (bitEncode no, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := haplotypeInferencePureParsimony_mem_NP
  refine ⟨p, R, hR, (h _).mp yes_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode no, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [no_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.HaplotypeInferencePureParsimonyMemNP
