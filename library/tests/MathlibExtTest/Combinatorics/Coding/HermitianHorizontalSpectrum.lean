/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.HermitianHorizontalSpectrum
import MathlibExt.Combinatorics.Coding.HermitianEvaluationPoints
import Mathlib.Tactic.NormNum

/-!
# Horizontal fibers over nine elements

At order two the lines of ordinates one and minus one eliminate eight of the twenty-seven
curve points. Replacing either by the zero ordinate would eliminate only five points.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace HermitianHorizontalSpectrumTest

open MathlibExt.Combinatorics.Coding.HermitianHorizontalSpectrum Finset Polynomial

/-- **Two horizontal secants over the nine-element field.**
For the Hermitian curve over any quadratic extension of the field of three elements, the
horizontal line at zero has one point and that at one has four. The degree-two product from
ordinates $1,-1$ has evaluation weight $19$ on the $27$ curve points.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.23(3)–(5), p. 111; the exercise asks for a total-degree weight bound and
parameters of the bivariate evaluation code; the test here specializes to p=3: the 0 and 1
slices have sizes one and four, and the product at roots ±1 has weight 19 of 27. -/
theorem two_secants (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 3) K]
    (h : Module.finrank (ZMod 3) K = 2) :
    #{x : K | (0 : K)^3+0 = x^4} = 1 ∧ #{x : K | (1 : K)^3+1 = x^4} = 4 ∧
      #((points 3 K).filter fun z ↦ (z.2 - 1) * (z.2 + 1) ≠ 0) = 19 := by
  have h₂ : (2 : K) ≠ 0 := by
    have H := (algebraMap (ZMod 3) K).injective.ne (by decide : (2 : ZMod 3) ≠ 0)
    simpa only [map_ofNat, map_zero] using H
  have hd : (1 : K) ≠ -1 := by intro he; apply h₂; linear_combination he
  have hcount (y : K) : #{x : K | y^3+y = x^4} =
      if Algebra.trace (ZMod 3) K y = 0 then 1 else 4 := by
    have H : Nat.card {x : K // y^3 + y = x^(3+1)} =
        if Algebra.trace (ZMod 3) K y = 0 then 1 else 3+1 := by
      have := FiniteField.hermitian_horizontal_count (ZMod 3) K h y
      rwa [Nat.card_zmod] at this
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at H
    exact H
  have ht1 : Algebra.trace (ZMod 3) K 1 ≠ 0 := by
    rw [← map_one (algebraMap (ZMod 3) K), Algebra.trace_algebraMap, h]; decide
  refine ⟨by simpa using hcount 0, by simpa [ht1] using hcount 1, ?_⟩
  have hneg : (-1 : K)^3 + (-1) ≠ 0 := by intro he; apply h₂; linear_combination -he
  let B : Finset K := {1, -1}
  have hb b (hmem : b ∈ B) : b^3+b ≠ 0 := by
    rcases mem_insert.mp hmem with he | he
    · simpa [he, one_add_one_eq_two] using h₂
    · exact (mem_singleton.mp he) ▸ hneg
  have he := spectrum h B
  rw [filter_eq_empty_iff.mpr hb, filter_true_of_mem hb, card_empty, zero_add] at he
  have hn : #((points 3 K).filter fun z ↦ (z.2 - 1) * (z.2 + 1) = 0) = 8 := by
    simpa [B, hd, sub_neg_eq_add] using he
  have ht := (points 3 K).card_filter_add_card_filter_not (fun z ↦ (z.2 - 1) * (z.2 + 1) = 0)
  have hP : (points 3 K).card = 27 := by
    have H : Nat.card {z : K × K // z.2^3 + z.2 = z.1^(3+1)} = 3^3 := by
      have := (FiniteField.hermitian_affine_grid (ZMod 3) K h).2.2
      rwa [Nat.card_zmod] at this
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at H
    simpa [points] using H
  rw [hn, hP] at ht
  exact Nat.add_left_cancel (show 8 + _ = 8 + 19 from ht)

-- The concrete field exists; no additional assumptions about traces or fibers are required.
example : let K := GaloisField 3 2
    letI : Fintype K := Fintype.ofFinite _
    letI : DecidableEq K := Classical.decEq _
    #((points 3 K).filter fun z ↦ (z.2 - 1) * (z.2 + 1) ≠ 0) = 19 := by
  let : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  let : DecidableEq (GaloisField 3 2) := Classical.decEq _
  exact (two_secants _ (GaloisField.finrank 3 (by decide : 2 ≠ 0))).2.2

end HermitianHorizontalSpectrumTest
