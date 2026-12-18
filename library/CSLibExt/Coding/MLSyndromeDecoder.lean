/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

namespace Cslib.CodingTheory.LinearCode

open scoped ENNReal

/-- **Maximum-likelihood syndrome decoding for additive noise.** For any linear code given by
its parity-check matrix over a finite field and any distribution of the additive noise, there
is a table choosing a most probable error for each attainable syndrome. Subtracting that
error gives a maximum-likelihood codeword. Each decoding region is the translate of the
zero region by its codeword; in particular every codeword has the same error probability,
so maximum error equals average error, even if likelihoods tie.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of 16 August 2024,
§18.6, Definition 18.11 and Theorem 18.12, pp. 362–363, for uniform messages.
The statement for an arbitrary prior is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exists_ml_syndrome_decoder {F ι ρ : Type*} [Field F] [Finite F]
    [Fintype ι] (H : Matrix ρ ι F) (ν : PMF (ι → F)) :
    ∃ T : (ρ → F) → (ι → F),
      (∀ z, syndrome H (T (syndrome H z)) = syndrome H z ∧ ν z ≤ ν (T (syndrome H z))) ∧
      let g := syndromeDecode H T
      (∀ y, g y ∈ ofParityCheck H ∧ ∀ c ∈ ofParityCheck H, ν (y - c) ≤ ν (y - g y)) ∧
      (∀ c ∈ ofParityCheck H, ∀ y, g y = c ↔ g (y - c) = 0) ∧
      (∀ c ∈ ofParityCheck H, ν.toOuterMeasure {z | g (c + z) ≠ c} =
        ν.toOuterMeasure {z | T (syndrome H z) ≠ z}) ∧
      ∀ π : PMF (ofParityCheck H),
        (⨆ c : ofParityCheck H, ν.toOuterMeasure {z | g (c.val + z) ≠ c.val}) =
          ∑' c : ofParityCheck H, π c * ν.toOuterMeasure {z | g (c.val + z) ≠ c.val} := by
  classical
  letI := Fintype.ofFinite F
  have htable (s : ρ → F) : ∃ t : ι → F, ∀ z, syndrome H z = s → syndrome H t = s ∧ ν z ≤ ν t := by
    let A := Finset.univ.filter fun z => syndrome H z = s
    by_cases h : A.Nonempty
    · obtain ⟨t, ht, hmax⟩ := A.exists_max_image ν h
      exact ⟨t, fun z hz => ⟨(Finset.mem_filter.mp ht).2, hmax _ (by simpa [A] using hz)⟩⟩
    · exact ⟨0, fun z hz => (h ⟨z, by simpa [A] using hz⟩).elim⟩
  choose T hT using htable
  have hshift (c : ι → F) (hc : c ∈ ofParityCheck H) (z : ι → F) :
      syndromeDecode H T (c + z) = c + syndromeDecode H T z := by
    simp only [syndromeDecode, syndrome_add_of_mem hc, add_sub_assoc]
  have herr (c : ι → F) (hc : c ∈ ofParityCheck H) :
      {z | syndromeDecode H T (c + z) ≠ c} = {z | T (syndrome H z) ≠ z} := by
    ext z
    change (syndromeDecode H T (c + z) ≠ c) ↔ _
    rw [hshift c hc, ne_eq, add_eq_left]
    change (¬ z - T (syndrome H z) = 0) ↔ T (syndrome H z) ≠ z
    rw [sub_eq_zero, ne_comm]
  refine ⟨T, fun z => hT _ _ rfl, fun y => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_ofParityCheck, syndromeDecode, syndrome_sub, (hT _ y rfl).1, sub_self]
  · intro c hc
    have e : syndrome H (y - c) = syndrome H y := by
      rw [syndrome_sub, mem_ofParityCheck.mp hc, sub_zero]
    simpa only [syndromeDecode, sub_sub_cancel] using (hT _ _ e).2
  · intro c hc y
    have h := hshift c hc (y - c)
    rw [show c + (y - c) = y by abel] at h
    rw [h, add_eq_left]
  · intro c hc
    rw [herr c hc]
  · intro π
    simp only [herr _ (Subtype.property _), iSup_const, ENNReal.tsum_mul_right, π.tsum_coe,
      one_mul]

end Cslib.CodingTheory.LinearCode
