/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasUniform
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodPrimeDvdDiscr
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Tactic.NormNum

/-!
# Uniform and exceptional Lucas ranks

The discriminant of $U(38,1)$ is divisible by $2,3,5$. Its period quotient at $5$ is two.
For $U(8,1)$ the valuations at two and three are three and two respectively.
-/

namespace MathlibExtTest.LucasUniform

open MetaMathlibExt Finset

private abbrev seq (P : ℤ) : LucasSequenceParams := ⟨P, 1, by decide⟩

private theorem nondegenerate {P : ℤ} (h : 2 < P) : IsNondegenerateLucasPair P 1 := by
  refine ⟨by decide, fun a b hs hm hf => ?_⟩
  have hb : b ≠ 0 := by intro hz; simp [hz] at hm
  have hab := (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hb)).mp
    (show ‖a‖ / ‖b‖ = 1 by rw [← norm_div, hf.norm_eq_one])
  have hprod : ‖a‖ * ‖b‖ = 1 := by rw [← norm_mul, hm]; simp
  have hsum := norm_add_le a b
  rw [hs, Complex.norm_intCast] at hsum
  have hP : (2 : ℝ) < P := by exact_mod_cast h
  nlinarith [le_abs_self (P : ℝ)]

example (i : ℕ) (hi : 1 ≤ i) (r : ZMod (5 ^ i)) :
    lucasUPeriod (seq 38) (5 ^ i) = 5 ^ i * 2 ∧
    ((range (lucasUPeriod (seq 38) (5 ^ i))).filter
      fun k => (lucasU (seq 38) k : ZMod (5 ^ i)) = r).card = 2 := by
  have h := lucasU_uniform_of_prime_dvd_discr (seq 38) (nondegenerate (by decide)) 5
    Nat.prime_five (by decide) (by decide)
  have hπ := ((lucasUPeriod_prime_dvd_discr (seq 38) 5 Nat.prime_five (by decide)).2 rfl).2.2
    (by decide) (by decide) 1 le_rfl
  rw [pow_one] at hπ
  obtain ⟨-, ht, hc⟩ := h.2.1 le_rfl i hi
  have hE : lucasUPeriod (seq 38) 5 / lucasURestrictedPeriod (seq 38) 5 = 2 := by
    rw [hπ, h.1.1]
  exact ⟨ht.trans (by rw [hE]), (hc r).trans hE⟩

example (r : ZMod 16) :
    ((range (lucasUPeriod (seq 38) 16)).filter fun k => (lucasU (seq 38) k : ZMod 16) = r).card =
      1 := by
  have h := lucasU_uniform_of_prime_dvd_discr (seq 38) (nondegenerate (by decide)) 2
    Nat.prime_two (by decide) (by decide)
  exact ((h.2.2.1 rfl).2 (by decide) 4 (by decide)).2 rfl r

example : lucasURestrictedPeriod (seq 38) 27 = 27 := by
  have h := lucasU_uniform_of_prime_dvd_discr (seq 38) (nondegenerate (by decide)) 3
    Nat.prime_three (by decide) (by decide)
  exact ((h.2.2.2.1 rfl).2 (by decide) 3 (by decide)).1

example : lucasURestrictedPeriod (seq 8) 8 = 2 ∧ lucasURestrictedPeriod (seq 8) 16 = 4 := by
  have h := lucasU_uniform_of_prime_dvd_discr (seq 8) (nondegenerate (by decide)) 2
    Nat.prime_two (by decide) (by decide)
  have hv : padicValInt 2 (seq 8).p = 3 := by
    rw [padicValInt.of_ne_one_ne_zero]
    exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hr := h.2.2.2.2.1 rfl 3 (by decide) hv
  exact ⟨hr 3 (by decide), hr 4 (by decide)⟩

example : lucasURestrictedPeriod (seq 8) 9 = 3 ∧ lucasURestrictedPeriod (seq 8) 27 = 9 := by
  have h := lucasU_uniform_of_prime_dvd_discr (seq 8) (nondegenerate (by decide)) 3
    Nat.prime_three (by decide) (by decide)
  have hv : padicValInt 3 ((seq 8).p ^ 2 - (seq 8).q) = 2 := by
    rw [padicValInt.of_ne_one_ne_zero]
    exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hr := h.2.2.2.2.2 rfl 2 le_rfl hv
  exact ⟨hr 2 (by decide), hr 3 (by decide)⟩

end MathlibExtTest.LucasUniform
