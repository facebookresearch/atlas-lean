/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
import MathlibExt.NumberTheory.StarkHeegner.ActualTwists
import MathlibExt.NumberTheory.StarkHeegner.ArithmeticReduction
import MathlibExt.NumberTheory.StarkHeegner.LogReduction
import MathlibExt.NumberTheory.StarkHeegner.TwistedBounds

/-!
# The Stark–Heegner theorem

A count of reduced forms handles the small radicands. For a remaining candidate the principal
form is the unique reduced form of its discriminant. Its twists at conductors 21 and 33 approximate
two fixed real unit logarithms with exponentially small errors; a lower bound on their nonzero
linear form excludes the candidate.
-/

namespace MetaMathlibExt

open StarkHeegner

/-- **Stark–Heegner theorem.** Let $d$ be a positive squarefree integer and let $K$ be a number
field of degree $2$ over $\mathbb{Q}$ that contains an element $x$ with $x^2 = -d$, so that
$K = \mathbb{Q}(\sqrt{-d})$. Then $K$ has class number $1$ if and only if
$d \in \{1, 2, 3, 7, 11, 19, 43, 67, 163\}$.

Source: K. Heegner, *Diophantische Analysis und Modulfunktionen*,
Mathematische Zeitschrift 56 (1952), 227–253; A. Baker, *Linear forms in the
logarithms of algebraic numbers*, Mathematika 13–15 (1966–1968); H. M. Stark,
*A complete determination of the complex quadratic fields of class-number one*,
Michigan Mathematical Journal 14 (1967), 1–27; see also
https://en.wikipedia.org/wiki/Stark%E2%80%93Heegner_theorem. -/
public theorem stark_heegner_theorem (d : ℕ) (hd_pos : 0 < d) (hd_sf : Squarefree d)
    (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2)
    (hsqrt : ∃ x : K, x ^ 2 = algebraMap ℚ K (-(d : ℚ))) :
    NumberField.classNumber K = 1 ↔
    d ∈ ({1, 2, 3, 7, 11, 19, 43, 67, 163} : Finset ℕ) := by
  obtain ⟨x, hx⟩ := hsqrt
  have hx' : x ^ 2 = -(d : K) := by simpa using hx
  have hred := classNumber_one_iff_list_or_inert hd_pos hd_sf hdeg hx'
  refine ⟨fun h ↦ ?_, fun hm ↦ hred.mpr (Or.inl hm)⟩
  rcases hred.mp h with hm | ⟨hcut, hp, hr, -⟩
  · exact hm
  have hcount := classNumber_eq_reduced_count hd_pos hd_sf hdeg hx'
  rw [ite_eq_left (by omega : d % 4 = 3), h] at hcount
  obtain ⟨hy, hz, h21, h33⟩ := actual_twisted_estimates hp (by omega) hr hcount.symm
  let y := gaussClassNumber (-(21 * (d : ℤ)))
  let z := gaussClassNumber (-(33 * (d : ℤ)))
  have hlog := unit_log_lower_bound (35 * y) (22 * z) (Nat.mul_pos (by decide) hy)
    (Nat.mul_pos (by decide) hz)
  have hlt := cutoff_of_twisted_estimates d y z hy hz h21 h33 (by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlog)
  omega

end MetaMathlibExt
