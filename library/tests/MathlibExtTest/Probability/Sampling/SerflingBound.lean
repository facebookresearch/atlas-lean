/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Sampling.SerflingBound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for Serfling's bound

* Hoeffding's bound for sampling without replacement, `Finset.card_sample_tail_le`, follows from
  Serfling's bound, since $N/(N - n + 1) \ge 1$ for $1 \le n \le N$.
* A population of 4 units with values $0, 0, 1, 1$: exactly one of the six pairs has a sum at least
  $2$, within the bound $6 e^{-4/3}$.
* The whole population ($n = N$, $N \ge 1$) is not in the upper tail for $t > 0$: the bound is
  below $1$.
-/

open Finset

namespace MathlibExtTest.Probability.Sampling.SerflingBound

/-- Hoeffding's bound for sampling without replacement follows from Serfling's bound: the factor
$N/(N - n + 1)$ is at least $1$ for $1 \le n \le N$, and for $n > N$ both sides are $0$. -/
theorem card_sample_tail_le_of_serfling {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {R t : ℝ} (hR : 0 < R) (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ R) (n : ℕ) (ht : 0 ≤ t) :
    (#{S ∈ powersetCard n s |
        n * ((∑ i ∈ s, c i) / #s) + t * n * R ≤ ∑ i ∈ S, c i} : ℝ) ≤
      Real.exp (-(2 * n * t ^ 2)) * ((#s).choose n : ℝ) := by
  refine (card_sample_tail_le_serfling s c hR hc n ht).trans ?_
  rcases le_or_gt n (#s) with hn | hn
  · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
    have hn' : (n : ℝ) ≤ #s := by exact_mod_cast hn
    have hpos : (0 : ℝ) < #s - n + 1 := by linarith
    rw [div_le_iff₀ hpos]
    rcases Nat.eq_zero_or_pos n with rfl | h1
    · simp
    · have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
      have : 0 ≤ 2 * n * t ^ 2 := by positivity
      nlinarith [mul_nonneg this (sub_nonneg.2 h1')]
  · rw [Nat.choose_eq_zero_of_lt hn, Nat.cast_zero, mul_zero, mul_zero]

/-- The values $0, 0, 1, 1$ of 4 units. -/
private noncomputable def smallValues (i : Fin 4) : ℝ := if 2 ≤ i.val then 1 else 0

/-- For the 4 units with values $0, 0, 1, 1$ ($R = 1$, mean $1/2$) and $t = 1/2$, exactly one
of the six pairs has a sum at least $2 \cdot \frac12 + \frac12 \cdot 2 \cdot 1 = 2$, and the
count $1$ is within Serfling's bound $6 e^{-4/3}$. -/
theorem card_pairs_small :
    #{S ∈ powersetCard 2 (univ : Finset (Fin 4)) |
      (2 : ℕ) * ((∑ i, smallValues i) / #(univ : Finset (Fin 4))) + 1 / 2 * (2 : ℕ) * 1 ≤
        ∑ i ∈ S, smallValues i} = 1 ∧
    (1 : ℝ) ≤ Real.exp (-(2 * (2 : ℕ) * (1 / 2) ^ 2) * #(univ : Finset (Fin 4)) /
      (#(univ : Finset (Fin 4)) - (2 : ℕ) + 1)) * ((#(univ : Finset (Fin 4))).choose 2 : ℝ) := by
  have hS : ∀ S : Finset (Fin 4), ∑ i ∈ S, smallValues i = #{i ∈ S | 2 ≤ i.val} := by
    intro S
    simp only [smallValues]
    rw [sum_boole]
  have htot : ∑ i, smallValues i = 2 := by
    rw [hS univ]
    have : #({i ∈ (univ : Finset (Fin 4)) | 2 ≤ i.val}) = 2 := by decide
    rw [this]
    norm_num
  have hcount : #{S ∈ powersetCard 2 (univ : Finset (Fin 4)) |
      (2 : ℕ) * ((∑ i, smallValues i) / #(univ : Finset (Fin 4))) + 1 / 2 * (2 : ℕ) * 1 ≤
        ∑ i ∈ S, smallValues i} = 1 := by
    rw [htot]
    have e : ∀ S : Finset (Fin 4), ((2 : ℕ) : ℝ) * (2 / #(univ : Finset (Fin 4))) +
        1 / 2 * (2 : ℕ) * 1 ≤ ∑ i ∈ S, smallValues i ↔ 2 ≤ #{i ∈ S | 2 ≤ i.val} := by
      intro S
      rw [hS, card_univ, Fintype.card_fin]
      constructor
      · intro h
        norm_num at h
        exact_mod_cast h
      · intro h
        have : (2 : ℝ) ≤ #{i ∈ S | 2 ≤ i.val} := by exact_mod_cast h
        norm_num
        linarith
    rw [filter_congr fun S _ => e S]
    decide
  refine ⟨hcount, ?_⟩
  have h := card_sample_tail_le_serfling (univ : Finset (Fin 4)) smallValues one_pos
    (fun i _ => by unfold smallValues; split_ifs <;> norm_num) 2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [hcount] at h
  exact_mod_cast h

/-- For the whole population and $t > 0$, no sample is in the upper tail: Serfling's bound is
$\exp(-2 N^2 t^2) < 1$ when $N \ge 1$. -/
theorem card_whole_population {ι : Type*} (s : Finset ι) (c : ι → ℝ) {R t : ℝ}
    (hR : 0 < R) (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ R) (hs : s.Nonempty) (ht : 0 < t) :
    #{S ∈ powersetCard (#s) s |
      (#s : ℕ) * ((∑ i ∈ s, c i) / #s) + t * (#s : ℕ) * R ≤ ∑ i ∈ S, c i} = 0 := by
  have h := card_sample_tail_le_serfling s c hR hc (#s) ht.le
  have hN : (0 : ℝ) < #s := by exact_mod_cast card_pos.2 hs
  rw [Nat.choose_self, Nat.cast_one, mul_one] at h
  have hlt : Real.exp (-(2 * (#s : ℕ) * t ^ 2) * #s / (#s - (#s : ℕ) + 1)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < 2 * ((#s : ℕ) : ℝ) * t ^ 2 * #s := by positivity
    simp only [sub_self, zero_add, div_one]
    linarith
  have := h.trans_lt hlt
  exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)

end MathlibExtTest.Probability.Sampling.SerflingBound
