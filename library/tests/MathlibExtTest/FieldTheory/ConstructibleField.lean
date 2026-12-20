/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.ConstructibleField

/-!
# Tests for complex subfields closed for straightedge-and-compass construction

The tests check that `ℂ` itself and the infimum of the empty set of subfields are constructible,
that a constructible subfield contains both square roots `i` and `-i` of `-1`, and that the
subfield of real numbers contains the conjugate of each of its elements but not the square root
`i` of `-1`, so that neither it nor the prime subfield `⊥` is constructible. They also take the
least constructible subfield containing `i`.
-/

namespace MathlibExtTest.FieldTheory.ConstructibleField

open ComplexConjugate

-- `ℂ` itself is constructible.
example : (⊤ : Subfield ℂ).IsLipmanConstructible := Subfield.isLipmanConstructible_top

-- The infimum of the empty set of subfields, which is `ℂ`, is constructible.
example : (sInf (∅ : Set (Subfield ℂ))).IsLipmanConstructible :=
  Subfield.IsLipmanConstructible.sInf fun _ h => absurd h (Set.notMem_empty _)

-- A constructible subfield contains both square roots of its element `-1`.
example {E : Subfield ℂ} (hE : E.IsLipmanConstructible) : Complex.I ∈ E ∧ -Complex.I ∈ E :=
  ⟨hE.2 (-1) (neg_mem (one_mem E)) Complex.I Complex.I_sq,
    hE.2 (-1) (neg_mem (one_mem E)) (-Complex.I) (by rw [neg_sq, Complex.I_sq])⟩

-- The real numbers, as a subfield of `ℂ`.
private noncomputable abbrev realSubfield : Subfield ℂ := Complex.ofRealHom.fieldRange

-- The real subfield contains the complex conjugate of each of its elements.
example : ∀ z ∈ realSubfield, conj z ∈ realSubfield := by
  intro z hz
  obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.mp hz
  exact RingHom.mem_fieldRange.mpr ⟨x, by simp⟩

-- The real subfield does not contain `i`, a square root of its element `-1`.
private theorem I_notMem_realSubfield : Complex.I ∉ realSubfield := by
  intro h
  obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp h
  have him := congrArg Complex.im hx
  simp at him

example : ¬ realSubfield.IsLipmanConstructible := fun h =>
  I_notMem_realSubfield (h.2 (-1) (neg_mem (one_mem _)) Complex.I Complex.I_sq)

-- The prime subfield `⊥` lies in the real subfield, so it is not constructible either.
example : ¬ (⊥ : Subfield ℂ).IsLipmanConstructible := fun h =>
  I_notMem_realSubfield
    ((bot_le : (⊥ : Subfield ℂ) ≤ realSubfield) (h.2 (-1) (neg_mem (one_mem _)) Complex.I
      Complex.I_sq))

-- The least constructible subfield containing `i` contains its conjugate `-i`.
example : ∃ E : Subfield ℂ, Complex.I ∈ E ∧ -Complex.I ∈ E ∧
    IsLeast {F : Subfield ℂ | ({Complex.I} : Set ℂ) ⊆ F ∧ F.IsLipmanConstructible} E := by
  obtain ⟨E, hE⟩ := Subfield.exists_isLeast_isLipmanConstructible {Complex.I}
  have hI : Complex.I ∈ E := hE.1.1 rfl
  exact ⟨E, hI, by simpa using hE.1.2.1 Complex.I hI, hE⟩

end MathlibExtTest.FieldTheory.ConstructibleField
