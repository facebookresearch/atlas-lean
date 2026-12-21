/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.TraceSubcodeDimensions

/-! # Two lines over the four-element field with opposite dimension behavior -/

namespace Cslib.CodingTheory.LinearCodeTests.TraceSubcodeDimensions

open Module LinearCode Submodule

private abbrev K := ZMod 2
private abbrev E := GaloisField 2 2
private noncomputable abbrev tr := Algebra.trace K E
private noncomputable abbrev T (C : LinearCode E (Fin 2)) :=
  ((tr.compLeft (Fin 2)).comp (C.subtype.restrictScalars K)).range
private noncomputable abbrev S (C : LinearCode E (Fin 2)) :=
  (C.restrictScalars K).comap ((Algebra.linearMap K E).compLeft (Fin 2))

private def enc {F : Type*} [Field F] (a : F) : F →ₗ[F] (Fin 2 → F) :=
  (LinearMap.id : F →ₗ[F] F).smulRight ![1, a]
private abbrev line {F : Type*} [Field F] (a : F) := (enc a).range

private lemma dim_line {F : Type*} [Field F] (a : F) : finrank F (line a) = 1 := by
  apply (LinearMap.finrank_range_of_inj (f := enc a) ?_).trans (finrank_self F)
  intro x y h
  simpa [enc] using congrFun h 0

private lemma mem_line {F : Type*} [Field F] (a : F) (w : Fin 2 → F) :
    w ∈ line a ↔ w 1 = w 0 * a := by
  constructor
  · rintro ⟨z, rfl⟩; simp [enc]
  · intro h; refine ⟨w 0, ?_⟩; funext i; fin_cases i <;> simp [enc, h]

private lemma trace_base (v : K) : tr (algebraMap K E v) = 0 := by
  rw [tr, Algebra.trace_algebraMap, GaloisField.finrank 2 (by decide : 2 ≠ 0)]
  exact (show ∀ u : K, 2 • u = 0 by decide) v

-- Take a slope of trace one: it cannot belong to the embedded base field. Its line has
-- full binary trace image but contains no nonzero embedded binary word.
example : ∃ a : E, (∀ x : K, algebraMap K E x ≠ a) ∧ finrank E (line a) = 1 ∧
    finrank K (T (line a)) = 2 ∧ finrank K (S (line a)) = 0 := by
  obtain ⟨a, ha⟩ := Algebra.trace_surjective K E 1
  change tr a = 1 at ha
  have h1 : tr 1 = 0 := by simpa only [map_one] using trace_base 1
  refine ⟨a, fun x hx ↦ zero_ne_one ((trace_base x).symm.trans (hx ▸ ha)), dim_line a, ?_, ?_⟩
  · have ht : T (line a) = ⊤ := by
      apply top_unique
      intro w _
      let z := w 0 • a + (w 1 - w 0 * tr (a * a)) • (1 : E)
      refine ⟨⟨enc a z, z, rfl⟩, ?_⟩
      funext i
      change tr ((enc a z) i) = w i
      fin_cases i <;> simp [enc, z, add_mul, h1, ha, smul_eq_mul]
    rw [ht, finrank_top, finrank_fin_fun]
  · apply Submodule.finrank_eq_zero.mpr ((S (line a)).eq_bot_iff.mpr ?_)
    intro w hw
    have h := (mem_line a _).mp hw
    change algebraMap K E (w 1) = algebraMap K E (w 0) * a at h
    have hzero : w 0 = 0 := by
      have hz := congrArg tr h
      rw [trace_base, ← Algebra.smul_def, map_smul, ha, smul_eq_mul, mul_one] at hz
      exact hz.symm
    rw [hzero, map_zero, zero_mul, ← map_zero (algebraMap K E)] at h
    funext i; fin_cases i
    · exact hzero
    · exact (algebraMap K E).injective h

-- In contrast, the base-defined diagonal line has trace image and subfield subcode both
-- equal to the binary diagonal; both dimensions are one, not two and zero.
example : finrank K (T (line (1 : E))) = 1 ∧ finrank K (S (line (1 : E))) = 1 := by
  have ht : T (line (1 : E)) = line (1 : K) := by
    ext w
    rw [mem_line, mul_one]
    constructor
    · rintro ⟨v, rfl⟩
      change tr (v.val 1) = tr (v.val 0)
      exact congrArg tr (by simpa using (mem_line 1 _).mp v.property)
    · intro h
      obtain ⟨z, hz⟩ := Algebra.trace_surjective K E (w 0)
      refine ⟨⟨enc 1 z, z, rfl⟩, ?_⟩
      funext i; change tr ((enc 1 z) i) = w i
      fin_cases i <;> simpa [enc, h] using hz
  have hs : S (line (1 : E)) = line (1 : K) := by
    ext w
    change ((algebraMap K E) ∘ w) ∈ line 1 ↔ w ∈ line 1
    rw [mem_line, mem_line, mul_one, mul_one]
    exact (algebraMap K E).injective.eq_iff
  rw [ht, hs, dim_line]
  trivial

-- A four-dimensional code in five GF(4) coordinates has at least three binary subfield
-- dimensions and between four and five binary trace dimensions.
example (C : LinearCode E (Fin 5)) (hk : finrank E C = 4) :
    let T := ((tr.compLeft (Fin 5)).comp (C.subtype.restrictScalars K)).range
    let S := (C.restrictScalars K).comap ((Algebra.linearMap K E).compLeft (Fin 5))
    4 ≤ finrank K T ∧ finrank K T ≤ 5 ∧ 3 ≤ finrank K S := by
  obtain ⟨hlo, hhi, hS, _⟩ := trace_subfield_dimensions K C
  rw [hk, GaloisField.finrank 2 (by decide : 2 ≠ 0)] at hS
  exact ⟨hk ▸ hlo, hhi.trans (min_le_left ..), by omega⟩

end Cslib.CodingTheory.LinearCodeTests.TraceSubcodeDimensions
