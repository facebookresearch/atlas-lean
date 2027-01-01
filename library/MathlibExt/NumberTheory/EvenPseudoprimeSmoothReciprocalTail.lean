/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Rankin's bound for reciprocal sums of smooth numbers

For `2 ≤ y < x` and `0 < s < 1`, the sum of `1 / n` over the `y`-smooth integers `n > x` is at
most `x ^ (-s)` times the sum of `n ^ (-(1 - s))` over all `y`-smooth integers.

## Implementation notes

The proof is Rankin's trick, with summability from
`EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric`.
-/

namespace MetaMathlibExt

public section

/-- **Rankin's bound for reciprocal sums of smooth numbers.** Let $x, y, s$ be real numbers with
$2 \le y < x$ and $0 < s < 1$. Call a positive integer $y$-smooth if all its prime factors are
at most $y$ (so $1$ is $y$-smooth). Let $S(x, y)$ be the sum of $1/n$ over the $y$-smooth
integers $n > x$, and let $\zeta(\sigma, y)$ be the sum of $n^{-\sigma}$ over all $y$-smooth
integers $n$. Then $S(x, y) \le x^{-s} \zeta(1 - s, y)$.

Both sums are unconditional sums of real numbers, which take the value $0$ for a family that is
not summable; the statement asserts only the inequality between these values, not that the
series converge.

Source: Cheng, Kinlaw and Nguyen, *The Reciprocal Sum of Even Pseudoprimes*, Journal of
Integer Sequences 29 (2026), Article 26.1.3, Lemma 8, display (smooth1)
(`jis-2026-26.1.3-lem-8`). -/
public theorem smoothReciprocalTail_le_rpow_mul_smoothZeta {x y s : ℝ} (hy : 2 ≤ y)
    (hyx : y < x) (hs0 : 0 < s) (hs1 : s < 1) :
    ∑' n : {n : ℕ // n ∈ Nat.smoothNumbers (⌊y⌋₊ + 1) ∧ x < n}, (1 : ℝ) / n ≤
      x ^ (-s) * ∑' n : Nat.smoothNumbers (⌊y⌋₊ + 1), (n : ℝ) ^ (-(1 - s))
    := by
  have hx : 0 < x := by linarith
  -- `n ↦ n ^ (-(1 - s))` is completely multiplicative and below `1` at every prime.
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ (-(1 - s))
      map_one' := by simp
      map_mul' := fun m n => by
        push_cast
        exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n) }
  have hsum : Summable (fun m : Nat.smoothNumbers (⌊y⌋₊ + 1) => (m : ℝ) ^ (-(1 - s))) := by
    refine (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := f) (fun {p} hp => ?_) (⌊y⌋₊ + 1)).2.summable
    change ‖(p : ℝ) ^ (-(1 - s))‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  let ι : {n : ℕ // n ∈ Nat.smoothNumbers (⌊y⌋₊ + 1) ∧ x < n} → Nat.smoothNumbers (⌊y⌋₊ + 1) :=
    fun n => ⟨n.1, n.2.1⟩
  have hι : Function.Injective ι := fun a b h => Subtype.ext (Subtype.mk.inj h)
  -- Rankin's trick: `1 / n ≤ (n / x) ^ s / n` for `n > x`.
  have hterm (n : {n : ℕ // n ∈ Nat.smoothNumbers (⌊y⌋₊ + 1) ∧ x < n}) :
      (1 : ℝ) / n ≤ x ^ (-s) * (n : ℝ) ^ (-(1 - s)) := by
    have hn : x < (n : ℝ) := n.2.2
    have hnpos : 0 < (n : ℝ) := hx.trans hn
    have h1 : (1 : ℝ) / n = (n : ℝ) ^ (-s) * (n : ℝ) ^ (-(1 - s)) := by
      rw [← Real.rpow_add hnpos, show -s + -(1 - s) = (-1 : ℝ) by ring, Real.rpow_neg_one,
        one_div]
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hx hn.le (by linarith)) (by positivity)
  have htail0 : Summable (fun n : {n : ℕ // n ∈ Nat.smoothNumbers (⌊y⌋₊ + 1) ∧ x < n} =>
      (n : ℝ) ^ (-(1 - s))) := (hsum.comp_injective hι).congr fun _ => rfl
  have htail : Summable (fun n : {n : ℕ // n ∈ Nat.smoothNumbers (⌊y⌋₊ + 1) ∧ x < n} =>
      x ^ (-s) * (n : ℝ) ^ (-(1 - s))) := htail0.mul_left _
  have hsub : ∑' n : {n : ℕ // n ∈ Nat.smoothNumbers (⌊y⌋₊ + 1) ∧ x < n}, (n : ℝ) ^ (-(1 - s)) ≤
      ∑' n : Nat.smoothNumbers (⌊y⌋₊ + 1), (n : ℝ) ^ (-(1 - s)) :=
    htail0.tsum_le_tsum_of_inj ι hι (fun _ _ => by positivity) (fun _ => le_rfl) hsum
  calc ∑' n : {n : ℕ // n ∈ Nat.smoothNumbers (⌊y⌋₊ + 1) ∧ x < n}, (1 : ℝ) / n
      ≤ ∑' n : {n : ℕ // n ∈ Nat.smoothNumbers (⌊y⌋₊ + 1) ∧ x < n},
          x ^ (-s) * (n : ℝ) ^ (-(1 - s)) :=
        (Summable.of_nonneg_of_le (fun n => by positivity) hterm htail).tsum_le_tsum hterm htail
    _ = x ^ (-s) * ∑' n : {n : ℕ // n ∈ Nat.smoothNumbers (⌊y⌋₊ + 1) ∧ x < n},
          (n : ℝ) ^ (-(1 - s)) := tsum_mul_left
    _ ≤ x ^ (-s) * ∑' n : Nat.smoothNumbers (⌊y⌋₊ + 1), (n : ℝ) ^ (-(1 - s)) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)

end

end MetaMathlibExt
