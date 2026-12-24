/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.AffineAveragingSampler
import Mathlib.Tactic

open InformationTheory.AffineSampler Finset
open scoped BigOperators

namespace MathlibExtTest.InformationTheory.AffineAveragingSampler

/-- **Two queries attaining the Chebyshev bound.** For the one-bit indicator of true and the
actual two-query sampler, the mean estimate is $1/2$ and its variance is $1/8$. Exactly two
of the four seeds give absolute error at least $1/2$, so the bound $1/(4tε^2)$ equals the
observed probability $1/2$. Counting the boundary is essential in this example.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Proposition 3.28, pp. 68–69, and Theorem 3.30, p. 71; §3.6, Problem 3.7, p. 76. The
one-bit, two-query example attains the bound $1/(4tε^2)$ of `tail`: two of four seeds err by
≥1/2. -/
public theorem exact_two_queries :
    let f (x : Fin 1 → Bool) : ℝ := if x 0 then 1 else 0
    𝔼 u, estimate 2 f u = 1/2 ∧ 𝔼 u, (estimate 2 f u - 1/2)^2 = 1/8 ∧
      (univ.filter fun u ↦ (1/2 : ℝ) ≤ |estimate 2 f u - 1/2|).card = 2 := by
  classical
  intro f
  let S := Fin (2 * width 1 2) → Bool
  let e := Equiv.funUnique (Fin 1) Bool
  have hf : 𝔼 x, f x = 1/2 := by
    have h := e.sum_comp (fun b : Bool ↦ if b then (1 : ℝ) else 0)
    change (∑ x, f x) = _ at h
    rw [Fintype.expect_eq_sum_div_card, h, Fintype.sum_bool]; norm_num
  have hv : 𝔼 x, (f x - 𝔼 y, f y)^2 = 1/4 := by
    rw [hf]
    have h (x) : (f x - 1/2)^2 = 1/4 := by dsimp [f]; split <;> norm_num
    simp only [h, Fintype.expect_const]
  obtain ⟨hmean, hvar⟩ := moments (by decide : 0 < 2) f
  rw [hf] at hmean
  rw [hv, hf] at hvar
  have hc : Fintype.card S = 4 := by simp [S, show width 1 2 = 1 by decide]
  refine ⟨hmean, hvar.trans (by norm_num), ?_⟩
  have hp (u : S) : 4 * (estimate 2 f u - 1/2)^2 =
      if (1/2 : ℝ) ≤ |estimate 2 f u - 1/2| then 1 else 0 := by
    simp only [estimate, f, Fin.sum_univ_two]
    cases sample 1 2 u 0 0 <;> cases sample 1 2 u 1 0 <;> norm_num
  have hsum := sum_congr (s₁ := (univ : Finset S)) rfl (fun u _ ↦ hp u)
  rw [← mul_sum, sum_boole] at hsum
  rw [Fintype.expect_eq_sum_div_card] at hvar
  change (∑ u : S, (estimate 2 f u - 1/2)^2) / (Fintype.card S : ℝ) = _ at hvar
  rw [hc] at hvar
  exact_mod_cast (show (((univ.filter fun u : S ↦ 1/2 ≤ |estimate 2 f u - 1/2|).card : ℕ) : ℝ) = 2
    by linarith)

-- With all two output bits retained, three queries already cannot have the uniform joint
-- law: there are only sixteen seeds, but sixty-four triples of two-bit strings.
example : ¬Function.Surjective (sample 2 3) := by
  intro h
  have hcard := Fintype.card_le_of_surjective (sample 2 3) h
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, show width 2 3 = 2 by decide]
    at hcard
  norm_num at hcard

-- A genuine projection: with δ=ε=1/2 the rounded budget is eight samples; a six-bit seed
-- supplies two three-bit field coordinates, and each returned symbol is just one bit.
example (f : (Fin 1 → Bool) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    ⌈1 / ((1/2 : ℝ) * (1/2)^2)⌉₊ = 8 ∧ 2 * width 1 8 = 6 ∧
      (univ.filter fun u ↦ (1/2 : ℝ) ≤ |estimate 8 f u - 𝔼 a, f a|).card ≤ 8 := by
  refine ⟨by norm_num, by decide, ?_⟩
  have h := tail (by decide : 0 < 8) f hf (by norm_num : (0 : ℝ) < 1/2)
  rw [show (2 : ℝ) ^ (2 * width 1 8) = 64 by rw [show 2 * width 1 8 = 6 by decide]; norm_num] at h
  exact_mod_cast (show
    (((univ.filter fun u ↦ (1/2 : ℝ) ≤ |estimate 8 f u - 𝔼 a, f a|).card : ℕ) : ℝ) ≤ 8
      by linarith)

end MathlibExtTest.InformationTheory.AffineAveragingSampler
