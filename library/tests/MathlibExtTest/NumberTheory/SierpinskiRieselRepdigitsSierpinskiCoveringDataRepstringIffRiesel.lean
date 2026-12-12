/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Ring.Finset
import MathlibExt.NumberTheory.SierpinskiRieselRepdigitsSierpinskiCoveringDataRepstringIffRiesel
import MathlibExt.NumberTheory.SierpinskiRieselRepdigitsInfiniteSierpinskiRepdigits

/-!
# Tests for the correspondence of repstring coverings

A seven-prime covering for padded binary repstrings of 78557 transfers to the negative
repetition class. The reverse transfer also works with a seed larger than its period.
Nineteen padding zeros give a 36-digit block; the repetition period is the product of
the seven covering primes. A binary repunit obstruction rules out a uniform Riesel
covering for repstrings of 3.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong,
*On Sierpiński and Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12,
Theorems 3.2 and 4.6.
-/

namespace MathlibExtTest.NumberTheory.SierpinskiRieselRepdigitsSierpinskiCoveringDataRepstringIffRiesel

open MetaMathlibExt

private def covering : Finset (ℕ × ℕ × ℕ) :=
  {(0, 2, 3), (1, 4, 5), (1, 3, 7), (11, 12, 13), (15, 18, 19), (27, 36, 37), (3, 9, 73)}

private theorem covering_classes :
    Int.IsCoveringSystem (covering.image fun s => ((s.1 : ℤ), s.2.1)) := by
  intro x
  have hfinite : ∀ i : Fin 36, ∃ s ∈ covering,
      (s.2.1 : ℤ) ∣ 36 ∧ (i : ℤ) ≡ s.1 [ZMOD s.2.1] := by decide
  let i : Fin 36 := ⟨(x % 36).toNat, by omega⟩
  obtain ⟨s, hs, hm, hi⟩ := hfinite i
  refine ⟨_, Finset.mem_image_of_mem _ hs, ?_⟩
  have hrep : (i : ℤ) = x % 36 := Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))
  rw [hrep] at hi
  exact ((Int.mod_modEq x 36).symm.of_dvd hm).trans hi

private theorem sierpinski_uniform {t : ℕ} (_ht : 1 ≤ t)
    (hmod : t ≡ 1 [MOD 70050435]) :
    IsSierpinskiCoveringData (repstring 2 78557 19 t) covering := by
  refine ⟨covering_classes, Finset.injOn_of_card_image_eq (by decide), ?_⟩
  have hdata : ∀ s ∈ covering, 1 ≤ s.2.1 ∧ s.2.2.Prime ∧
      s.2.2 ∣ 2 ^ s.2.1 - 1 ∧ s.2.2 ∣ 78557 * 2 ^ s.1 + 1 := by decide
  have hperiods : ∀ s ∈ covering,
      s.2.2 ∣ 70050435 ∧ (2 : ZMod s.2.2) ^ 36 = 1 := by decide
  intro s hs
  obtain ⟨hm, hp, hperiod, hfactor⟩ := hdata s hs
  obtain ⟨hpdiv, hB⟩ := hperiods s hs
  refine ⟨hm, hp, hperiod, ?_⟩
  have hcast : (repstring 2 78557 19 t : ZMod s.2.2) = (78557 : ZMod s.2.2) * t := by
    rw [repstring_eq_mul_geomSum (by decide : 2 ≤ 2 ^ (19 + (Nat.digits 2 78557).length))]
    have hdigits : 19 + (Nat.digits 2 78557).length = 36 := by decide
    rw [hdigits]
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, hB, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have htcast : (t : ZMod s.2.2) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff t 1 s.2.2).mpr (hmod.of_dvd hpdiv)
  have hzero := (ZMod.natCast_eq_zero_iff (78557 * 2 ^ s.1 + 1) s.2.2).mpr hfactor
  apply (ZMod.natCast_eq_zero_iff _ s.2.2).mp
  push_cast at hzero ⊢
  simpa only [hcast, htcast, mul_one] using hzero

private theorem riesel_uniform :
    ∃ S : Finset (ℕ × ℕ × ℕ), ∀ t : ℕ, 1 ≤ t → (t : ℤ) ≡ -(1 : ℤ) [ZMOD 70050435] →
      IsRieselCoveringData (repstring 2 78557 19 t) S :=
  (sierpinskiCoveringData_repstring_iff_riesel (k := 78557) (𝔱 := 1) (w := 70050435)
    (by decide) (by decide) (by decide) 19).mp ⟨covering, fun _ => sierpinski_uniform⟩

private theorem riesel_pair : ∃ S : Finset (ℕ × ℕ × ℕ),
    IsRieselCoveringData (repstring 2 78557 19 70050434) S ∧
      IsRieselCoveringData (repstring 2 78557 19 140100869) S := by
  obtain ⟨S, hS⟩ := riesel_uniform
  exact ⟨S, hS _ (by decide) (by decide), hS _ (by decide) (by decide)⟩

private theorem sierpinski_pair : ∃ S : Finset (ℕ × ℕ × ℕ),
    IsSierpinskiCoveringData (repstring 2 78557 19 70050436) S ∧
      IsSierpinskiCoveringData (repstring 2 78557 19 140100871) S := by
  have hsource : ∃ S : Finset (ℕ × ℕ × ℕ), ∀ t : ℕ, 1 ≤ t →
      (t : ℤ) ≡ -(70050436 : ℤ) [ZMOD 70050435] →
        IsRieselCoveringData (repstring 2 78557 19 t) S := by
    obtain ⟨S, hS⟩ := riesel_uniform
    refine ⟨S, fun t ht hmod => hS t ht (hmod.trans ?_)⟩
    decide
  obtain ⟨S, hS⟩ := (sierpinskiCoveringData_repstring_iff_riesel (k := 78557)
    (𝔱 := 70050436) (w := 70050435) (by decide) (by decide) (by decide) 19).mpr hsource
  exact ⟨S, hS _ (by decide) (by decide), hS _ (by decide) (by decide)⟩

private theorem no_uniform_riesel_three : ¬ ∃ S : Finset (ℕ × ℕ × ℕ), ∀ t : ℕ, 1 ≤ t →
    (t : ℤ) ≡ -(2 : ℤ) [ZMOD 5] → IsRieselCoveringData (repstring 2 3 0 t) S := by
  intro hR
  obtain ⟨S, hS⟩ := (sierpinskiCoveringData_repstring_iff_riesel (k := 3) (𝔱 := 2)
    (w := 5) (by decide) (by decide) (by decide) 0).mpr hR
  have h := hS 2 (by decide) (Nat.ModEq.refl 2)
  have hrep : repstring 2 3 0 2 = 2 ^ 4 - 1 := by decide
  rw [hrep] at h
  exact not_isSierpinskiCoveringData_two_pow_sub_one (by decide : 1 ≤ 4) S h

end MathlibExtTest.NumberTheory.SierpinskiRieselRepdigitsSierpinskiCoveringDataRepstringIffRiesel
