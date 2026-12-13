/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinNonzeroResidueDensity
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum

/-! # Equidistribution on the four nonzero classes modulo five -/

namespace MathlibExtTest.MotzkinResidues
open MetaMathlibExt Finset

private def t (i : ℕ) : ℤ := [1, 1, 3, 7, 19].getD i 0
private def m (i : ℕ) : ℤ := [1, 1, 2, 4, 9].getD i 0

private lemma digit_values (i : ℕ) (hi : i < 5) :
    centralTrinomial 1 1 i = t i ∧ generalizedMotzkin 1 1 i = m i := by
  have a := List.getElem_of_eq centralTrinomial_one_one_values (i := i) (by simpa using hi)
  have b := List.getElem_of_eq generalizedMotzkin_one_one_values (i := i) (by simpa using hi)
  unfold t m
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
  simpa using And.intro a b


example (z : ZMod 5) (hz : z ≠ 0) :
    ({n | (generalizedMotzkin 1 1 n : ZMod 5) = z} : Set ℕ).HasDensity (9 / 40) := by
  have nonzero : ∀ i : Fin 5, ¬ (t i ≡ 0 [ZMOD 5]) := by decide
  have cover : ∀ u : (ZMod 5)ˣ, ∃ i : Fin 5, (u : ZMod 5) = (t i : ZMod 5) := by decide
  have res := generalizedMotzkin_nonzero_density 1 1 5 (by decide) (by decide) (by decide)
    (fun i hi => (digit_values i hi).1 ▸ nonzero ⟨i, hi⟩) ((Subgroup.eq_top_iff' _).mpr (fun u => by
      obtain ⟨i, hi⟩ := cover u
      exact Subgroup.subset_closure ⟨i, i.isLt, hi.trans (congrArg _ (digit_values i i.isLt).1.symm)⟩)) z hz
  have A : (range 3).filter (fun n => generalizedMotzkin 1 1 n ≡ 0 [ZMOD 5]) = ∅ := by
    calc _ = (range 3).filter (fun n => m n ≡ 0 [ZMOD 5]) := filter_congr fun i hi => by
               rw [(digit_values i (by have := mem_range.mp hi; omega)).2]
         _ = _ := by decide
  have B : (range 4).filter (fun n => 1 * centralTrinomial 1 1 n ≡
      centralTrinomial 1 1 4 * centralTrinomial 1 1 (n + 1) [ZMOD 5]) = {2} := by
    calc _ = (range 4).filter (fun n => t n ≡ t 4 * t (n + 1) [ZMOD 5]) := filter_congr
               fun i hi => by
                 have lt := mem_range.mp hi
                 rw [one_mul, (digit_values i (by omega)).1, (digit_values 4 (by decide)).1,
                   (digit_values (i + 1) (by omega)).1]
         _ = _ := by decide
  have C : (range 4).filter (fun n => 1 * centralTrinomial 1 1 n ≡
      centralTrinomial 1 1 (n + 1) [ZMOD 5]) = {0} := by
    calc _ = (range 4).filter (fun n => t n ≡ t (n + 1) [ZMOD 5]) := filter_congr
               fun i hi => by
                 have lt := mem_range.mp hi
                 rw [one_mul, (digit_values i (by omega)).1, (digit_values (i + 1) (by omega)).1]
         _ = _ := by decide
  dsimp only at res
  simp only [one_mul] at B C res
  norm_num [A, B, C] at res
  exact res

-- Nonvanishing and generation of the trinomial digits do not replace the condition
-- p ∤ a. At a=0, b=2 the Motzkin residues cycle through ALL four units modulo five.
private lemma flat_trinomial (n : ℕ) : centralTrinomial 0 2 n = (2 : ℤ) ^ n := by
  unfold centralTrinomial
  rw [show trinomialLaurent 0 2 = LaurentPolynomial.C (2 : ℤ) by simp [trinomialLaurent],
    ← map_pow, ← LaurentPolynomial.single_eq_C]
  exact Finsupp.single_eq_same

example : (∀ u : (ZMod 5)ˣ, ∃ i : Fin 5, (u : ZMod 5) = centralTrinomial 0 2 i.val) ∧
    (∀ n, (generalizedMotzkin 0 2 n : ZMod 5) = (2 : ZMod 5) ^ (n % 4)) := by
  constructor
  · simp_rw [flat_trinomial]; push_cast; decide
  · intro n
    rw [cast_motzkin_of_cast_a_eq_zero 0 2 5 n (by simp)]
    have eq := Nat.mod_add_div n 4
    calc ((2 : ℤ) : ZMod 5) ^ n = (2 : ZMod 5) ^ (n % 4 + 4 * (n / 4)) := by rw [eq]; rfl
         _ = _ := by rw [pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide]; simp

-- The two exceptional digit tests would now select all four indices. These spurious
-- terms make the displayed zero-density expression 2/5, although 2^n is never 0 mod 5.
example : (range 4).filter (fun i =>
      2 * centralTrinomial 0 2 i ≡ centralTrinomial 0 2 4 * centralTrinomial 0 2 (i+1)
        [ZMOD 5]) = range 4 ∧
    (range 4).filter (fun i => 2 * centralTrinomial 0 2 i ≡ centralTrinomial 0 2 (i+1)
      [ZMOD 5]) = range 4 ∧ ∀ n, (generalizedMotzkin 0 2 n : ZMod 5) ≠ 0 := by
  simp_rw [flat_trinomial]
  exact ⟨by decide, by decide, fun n => by
    let : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
    have unit : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
    rw [cast_motzkin_of_cast_a_eq_zero 0 2 5 n (by simp)]; exact (unit.pow n).ne_zero⟩

end MathlibExtTest.MotzkinResidues
