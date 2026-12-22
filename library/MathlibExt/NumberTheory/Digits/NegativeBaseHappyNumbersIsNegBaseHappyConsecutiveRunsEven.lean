/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseHappyNegTwoIff
import MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseGoodOfEven

/-!
# Consecutive happy numbers in even negative bases

Applying goodness of a finite positive interval to the fixed point `1` gives arbitrarily long
runs of consecutive happy integers in every even base `b ≤ -4`.

## Main results

* `MetaMathlibExt.isNegBaseHappy_consecutive_runs_even` proves the existence of these runs.

Statements from Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The
Fibonacci Quarterly 62 (2024), no. 2, 125–129.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Arbitrarily long runs of consecutive happy numbers in even bases at most $-4$.** Let
$b \le -4$ be an even integer. For every natural number $N$ there is an integer $n$ such that
$n + i$ is $b$-happy for every $0 \le i < N$.

Source: Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The Fibonacci
Quarterly 62 (2024), Article 62-2/grundman11162023, Theorem 1.2. -/
public theorem isNegBaseHappy_consecutive_runs_even (b : ℤ) (hb : b ≤ -4) (heven : Even b)
    (N : ℕ) :
    ∃ n : ℤ, ∀ i < N, IsNegBaseHappy b (n + i) := by
  let T := (Finset.range N).image (fun i : ℕ => (i : ℤ) + 1)
  have hT : ∀ t ∈ T, 0 < t := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    omega
  have hg := isNegBaseGood_of_even b hb heven T hT
  have hcycle : (1 : ℤ) ∈ negBaseSqDigitCycles b := by
    refine ⟨one_pos, 1, one_pos, ?_⟩
    simpa [negBaseSqDigitSum_zero] using
      digitSum_cons (B := -b) (q := 0) (d := 1) (by omega) (by decide) (by omega)
  obtain ⟨n, _, k, hk, h⟩ := hg 1 hcycle
  refine ⟨n + 1, ?_⟩
  intro i hi
  refine ⟨k, hk, ?_⟩
  have ht : (i : ℤ) + 1 ∈ T := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  simpa only [add_assoc, add_comm, add_left_comm] using h _ ht

end

end MetaMathlibExt
