/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MaximalUnramifiedValuation

/-!
# Tests for the valuation of the maximal unramified extension

`MathlibExtTest.NumberTheory.MaximalUnramifiedValuation.every_extension` derives value-group,
discreteness, and uniformizer conclusions for every valuation extending the given valuation.
`MathlibExtTest.NumberTheory.MaximalUnramifiedValuation.uniformizer_powers` checks a nonzero
square and inverse of the uniformizer and the equality of any two extending valuations.

## Main results

* `MathlibExtTest.NumberTheory.MaximalUnramifiedValuation.every_extension`.
* `MathlibExtTest.NumberTheory.MaximalUnramifiedValuation.uniformizer_powers`.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*,
  book draft of 2022-05-26, §1.3.2, p. 24.
* J. S. Milne, *Algebraic Number Theory*, v3.08 (2020), Theorem 7.38, p. 123,
  and footnote 10, p. 127, https://www.jmilne.org/math/CourseNotes/ANT.pdf.
-/

namespace MathlibExtTest.NumberTheory.MaximalUnramifiedValuation

private theorem every_extension
    (K Ks Γ : Type*) [Field K] [Field Ks] [LinearOrderedCommGroupWithZero Γ]
    [Algebra K Ks] [IsSepClosure K Ks] (v : Valuation K Γ)
    [v.IsRankOneDiscrete] [CompleteSpace (WithVal v)]
    (π : K) (hπ : v.IsUniformizer π)
    (w : Valuation (IntermediateField.maximalUnramifiedSubextension v.valuationSubring K Ks) Γ)
    (hw : w.comap (algebraMap K _) = v) :
    w.valueGroup = v.valueGroup ∧
      ∃ hd : w.IsRankOneDiscrete, letI := hd; w.IsUniformizer (algebraMap K _ π) := by
  obtain ⟨w₀, -, huniq, hgroup, hd⟩ :=
    IntermediateField.maximalUnramifiedSubextension_valuation K Ks Γ v π hπ
  have heq := huniq w hw
  subst w
  exact ⟨hgroup, hd⟩

private theorem uniformizer_powers
    (K Ks Γ : Type*) [Field K] [Field Ks] [LinearOrderedCommGroupWithZero Γ]
    [Algebra K Ks] [IsSepClosure K Ks] (v : Valuation K Γ)
    [v.IsRankOneDiscrete] [CompleteSpace (WithVal v)]
    (π : K) (hπ : v.IsUniformizer π) :
    let Kur := IntermediateField.maximalUnramifiedSubextension v.valuationSubring K Ks
    ∃ w : Valuation Kur Γ,
      w.comap (algebraMap K Kur) = v ∧
      w (algebraMap K Kur (π ^ 2)) = v π ^ 2 ∧
      w (algebraMap K Kur π⁻¹) = (v π)⁻¹ ∧
      0 < w (algebraMap K Kur (π ^ 2)) ∧
      w (algebraMap K Kur (π ^ 2)) < w (algebraMap K Kur π) ∧
      1 < w (algebraMap K Kur π⁻¹) ∧
      ∀ w₁ w₂ : Valuation Kur Γ,
        w₁.comap (algebraMap K Kur) = v →
        w₂.comap (algebraMap K Kur) = v → w₁ = w₂ := by
  obtain ⟨w, hres, huniq, -, -⟩ :=
    IntermediateField.maximalUnramifiedSubextension_valuation K Ks Γ v π hπ
  have hval (x : K) : w (algebraMap K _ x) = v x :=
    congrArg (fun t : Valuation K Γ => t x) hres
  refine ⟨w, hres, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hval, map_pow]
  · rw [hval, map_inv₀]
  · rw [hval, map_pow]
    exact pow_pos hπ.val_pos _
  · rw [hval, hval, map_pow, pow_two]
    exact mul_lt_of_lt_one_left hπ.val_pos hπ.val_lt_one
  · rw [hval, map_inv₀]
    exact (one_lt_inv₀ hπ.val_pos).mpr hπ.val_lt_one
  · intro w₁ w₂ h₁ h₂
    exact (huniq w₁ h₁).trans (huniq w₂ h₂).symm

end MathlibExtTest.NumberTheory.MaximalUnramifiedValuation
