/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MidpointMedian
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # The midpoint median of a real sample in which one value holds a strict majority -/

@[expose] public section

namespace Multiset

/-- Let $D > 0$. Suppose $j$ assembled positions each have depth exactly $2D$, as for noiseless
two-copy sequence, and the remaining positions have an arbitrary finite multiset $\mathit{rest}$ of
real depths with $|\mathit{rest}| < j$. The midpoint median of all positions (both central order
statistics averaged, with repetitions counted) is $2D$. Rounding a two-copy contig depth $2D$
divided by this median returns $1$, not $2$. Wick et al. (2017), “Multiplicity”, use an assembly
median as a baseline; this strict-majority failure of the depth-only estimator is derived here. -/
theorem twoCopyMajority_median_failure {D : ℝ} (hD : 0 < D) {j : ℕ} (rest : Multiset ℝ)
    (hmajor : rest.card < j) :
    let s := Multiset.replicate j (2 * D) + rest
    s.midpointMedian = 2 * D ∧ round (2 * D / s.midpointMedian) = 1 := by
  let t := 2 * D
  let s := Multiset.replicate j t + rest
  have countCopies (a : ℝ) (n : ℕ) :
      ((Multiset.replicate n t).filter (· ≤ a)).card = if t ≤ a then n else 0 := by
    induction n with
    | zero => simp
    | succ n ih => by_cases h : t ≤ a <;> simp [Multiset.replicate_succ, h, ih]
  have hb (a : ℝ) (ha : a < t) : s.midpointMedian ∈ Set.Ioc a t := by
    apply Multiset.midpointMedian_mem_Ioc
    · have hc := Multiset.card_le_card (Multiset.filter_le (fun x => x ≤ a) rest)
      simp [s, countCopies, ha.not_ge]
      omega
    · simp [s, countCopies]
      omega
  have hm : s.midpointMedian = t := by
    apply le_antisymm (hb (t - 1) (by linarith)).2
    exact le_of_not_gt fun h => (lt_irrefl _) (hb _ h).1
  change s.midpointMedian = t ∧ round (t / s.midpointMedian) = 1
  exact ⟨hm, by rw [hm, div_self (by dsimp [t]; positivity), round_one]⟩

end Multiset
