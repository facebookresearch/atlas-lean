/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FibonacciGeneratingFunctions
import MathlibExt.NumberTheory.FibonacciGeneratingFunctionsClassification
import MathlibExt.NumberTheory.FibonacciGeneratingFunctionsKnappMRelations
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A small Knapp value on a two-sided Fibonacci orbit

The denominator $q^2-pq-p^2$ changes sign, but not magnitude, under either Fibonacci step.
Scaling all values by this fixed denominator therefore produces integers, even when the orbit
contains a pair with second coordinate zero. Minimize their absolute value and apply the
quadratic relation to the two neighbors. For every nonzero initial pair, this gives a pair of the
orbit with $5M^2 \le a^2 + ab - b^2$ or $a^2 + ab - b^2 \le -M^2$
(`knappM_sq_bounds_of_ne_zero`): the first when $a^2 + ab - b^2 > 0$ (Lemma 13, here) and the
second when $a^2 + ab - b^2 < 0$ (Lemma 12, in `MathlibExt.NumberTheory.KnappSmallNegative`).
-/

namespace MetaMathlibExt

private def normPair (v : ℤ × ℤ) : ℤ := v.2 ^ 2 - v.1 * v.2 - v.1 ^ 2

private theorem normPair_step (v : ℤ × ℤ) : normPair (fibonacciPairStep v) = -normPair v := by
  simp only [normPair, fibonacciPairStep]; ring

private theorem normPair_back (v : ℤ × ℤ) : normPair (fibonacciPairStepBack v) = -normPair v := by
  simp only [normPair, fibonacciPairStepBack]; ring

-- The minimum argument of Lemmas 12 and 13, for every nonzero initial pair: at a pair of the orbit
-- where `d * M`, with `d = q ^ 2 - p * q - p ^ 2`, has least absolute value, one of the two
-- inequalities holds.
public theorem knappM_sq_bounds_of_ne_zero (a b p q : ℤ) (hpq : (p, q) ≠ (0, 0)) :
    ∃ v ∈ fibonacciPairOrbit (p, q),
      5 * knappM a b v.1 v.2 ^ 2 ≤ ((a ^ 2 + a * b - b ^ 2 : ℤ) : ℚ) ∨
        ((a ^ 2 + a * b - b ^ 2 : ℤ) : ℚ) ≤ -knappM a b v.1 v.2 ^ 2 := by
  classical
  let d := normPair (p, q)
  have hd : d ≠ 0 := knappDen_ne_zero hpq
  let orbit := fibonacciPairOrbit (p, q)
  have hnorm : ∀ v ∈ orbit, normPair v = d ∨ normPair v = -d := by
    apply fibonacciPairOrbit_subset (s := {v | normPair v = d ∨ normPair v = -d}) _ _ (Or.inl rfl)
    · intro v hv; change _ ∨ _; rw [normPair_step]; rcases hv with h | h <;> simp [h]
    · intro v hv; change _ ∨ _; rw [normPair_back]; rcases hv with h | h <;> simp [h]
  let M (v : orbit) := knappM a b v.1.1 v.1.2
  have hint (v : orbit) : ∃ z : ℤ, (z : ℚ) = d * M v := by
    let x := v.1.1
    let y := v.1.2
    let N := (2 * x + y) * ((b - a) * x + a * y)
    have h (z : ℤ) (hz : z = normPair v) (h₀ : z ≠ 0) : (z : ℚ) * M v = N + (b - a) * z := by
      change (z : ℚ) * ((2 * (x : ℚ) + y) * (((b : ℚ) - a) * x + (a : ℚ) * y) /
        ((y : ℚ)^2 - x*y - (x : ℚ)^2) - a + b) = _
      have hz' : (y : ℚ)^2 - x*y - (x : ℚ)^2 = z := by exact_mod_cast hz.symm
      rw [hz']; dsimp only [N]; push_cast
      field_simp [show (z : ℚ) ≠ 0 by exact_mod_cast h₀]; ring
    rcases hnorm v v.2 with hpos | hneg
    · exact ⟨N + (b - a) * d, by push_cast; exact (h d hpos.symm hd).symm⟩
    · refine ⟨-(N + (b - a) * -d), ?_⟩
      have hn := h (-d) hneg.symm (neg_ne_zero.mpr hd)
      push_cast at hn ⊢
      linear_combination hn
  choose μ hμ using hint
  let next (v : orbit) : orbit := ⟨fibonacciPairStep v, (fibonacciPairOrbit_mapsTo _).1 v.2⟩
  let prev (v : orbit) : orbit := ⟨fibonacciPairStepBack v, (fibonacciPairOrbit_mapsTo _).2 v.2⟩
  have hrel (v : orbit) : M (next (next v)) = -3 * M (next v) - M v ∧
      M v ^ 2 + 3 * M v * M (next v) + M (next v) ^ 2 = ((a ^ 2 + a * b - b ^ 2 : ℤ) : ℚ) := by
    have hneq : (v.1.1,v.1.2) ≠ (0,0) := by
      intro e
      have he : normPair v = 0 := by change normPair (v.1.1,v.1.2) = 0; rw [e]; decide
      rcases hnorm v v.2 with h | h <;> omega
    simpa only [M, next, fibonacciPairStep, show v.1.2 + (v.1.1 + v.1.2) = v.1.1 + 2*v.1.2 by ring]
      using knappM_recurrence_and_quadratic a b v.1.1 v.1.2 hneq
  let _ : Nonempty orbit := ⟨⟨(p,q),0,Or.inl rfl⟩⟩
  let v := Function.argmin (fun w : orbit => (μ w).natAbs)
  have hmin (w : orbit) : μ v ^ 2 ≤ μ w ^ 2 :=
    Int.natAbs_le_iff_sq_le.mp
      (le_of_not_gt (Function.not_lt_argmin (fun w : orbit => (μ w).natAbs) w))
  have hp : μ (prev v) = -(3 * μ v + μ (next v)) := by
    have hu : next (prev v) = v := Subtype.ext (fibonacciPairStep_stepBack v)
    have hx := (hrel (prev v)).1
    rw [hu] at hx
    exact_mod_cast (show (μ (prev v) : ℚ) = -(3 * (μ v : ℚ) + μ (next v)) by
      rw [hμ, hμ, hμ]; linear_combination (d : ℚ) * hx)
  have hprev := hmin (prev v)
  rw [hp,neg_sq] at hprev
  have hdpos : 0 < (d : ℚ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hd)
  have hs := congrArg (fun z : ℚ => (d : ℚ)^2 * z) (hrel v).2
  refine ⟨v, v.2, ?_⟩
  rcases knapp_bounds_of_minimum (μ v) (μ (next v)) (hmin _) hprev with h | h
  · have hh : 5 * (μ v : ℚ)^2 ≤ (μ v : ℚ)^2 + 3 * μ v * μ (next v) + (μ (next v) : ℚ)^2 := by
      exact_mod_cast h
    rw [hμ,hμ] at hh
    exact Or.inl (le_of_mul_le_mul_left (by nlinarith only [hh, hs]) hdpos)
  · have hh : (μ v : ℚ)^2 + 3 * μ v * μ (next v) + (μ (next v) : ℚ)^2 ≤ -(μ v : ℚ)^2 := by
      exact_mod_cast h
    rw [hμ,hμ] at hh
    exact Or.inr (le_of_mul_le_mul_left (by nlinarith only [hh, hs]) hdpos)

-- Preserve the coprimality and goodness hypotheses of the source. The fixed-denominator argument
-- of `knappM_sq_bounds_of_ne_zero` only needs a nonzero initial pair and also works through a zero
-- orbit coordinate.
set_option linter.unusedVariables false in
/-- Lemma 13: if `a² + ab - b² > 0` and `p / q` (lowest terms) is good for
`(a, b)`, some consecutive pair of its family has
`5 M(a, b, H_n, H_{n+1})² ≤ a² + ab - b²`, with pairs as in Lemma 12.

Source: Knapp, *Fibonacci Generating Functions*, Journal of Integer
Sequences 27 (2024), Article 24.3.1, Lemma 13 (`jis-2024-24.3.1-lem-13`). -/
public theorem knappM_small_of_pos (a b p q : ℤ) (hD : 0 < a ^ 2 + a * b - b ^ 2)
    (hcop : Int.gcd p q = 1) (hq : q ≠ 0) (hgood : IsGibonacciGood a b ((p : ℚ) / q)) :
    ∃ v ∈ fibonacciPairOrbit (p, q),
      5 * knappM a b v.1 v.2 ^ 2 ≤ ((a ^ 2 + a * b - b ^ 2 : ℤ) : ℚ) := by
  obtain ⟨v, hv, h | h⟩ := knappM_sq_bounds_of_ne_zero a b p q (fun h => hq (congrArg Prod.snd h))
  · exact ⟨v, hv, h⟩
  · have he : (0 : ℚ) < ((a ^ 2 + a * b - b ^ 2 : ℤ) : ℚ) := by exact_mod_cast hD
    exact ⟨v, hv, by nlinarith only [h, he, sq_nonneg (knappM a b v.1 v.2)]⟩

end MetaMathlibExt
