/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.FibonacciWord
public import MathlibExt.NumberTheory.Digits.BeattySetComplement
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.InfiniteWord.FibonacciWordBeatty

/-!
# First differences of generalized Beatty sequences and the Fibonacci word

We prove `generalizedBeatty_diff_eq_fibInf`: for integers `p`, `q`, `r` and every `n ≥ 1`, the
difference `V(p, q, r)(n + 1) - V(p, q, r)(n)` is `p + q` if the letter `x_{n-1}` of the infinite
Fibonacci word is `1`, and `2p + q` if it is `0`. Conversely, a sequence whose first differences
from `n = 1` on follow the Fibonacci word over an alphabet `{a, b}` agrees from `n = 1` on with
`V(a - b, 2b - a, r')` for some integer `r'`.

## Implementation notes

Since `φ = 1 + 1/φ`, the difference `⌊(n + 1)φ⌋ - ⌊nφ⌋` is `1 + ⌊(n + 1)/φ⌋ - ⌊n/φ⌋`. The last
difference is `1` exactly when an integer `m` lies strictly between `n/φ` and `(n + 1)/φ`, that
is, when `n = ⌊mφ⌋`, and `0` otherwise. By `fibonacciWord_beatty_properties`, the letter `x_{n-1}`
is `0` exactly when `n = ⌊mφ⌋` for some integer `m`, which gives the first part. The second part
follows from the first, applied to `V(a - b, 2b - a, 0)`, whose first differences are `b` and `a`,
by induction from `n = 1`.

## References

* [J.-P. Allouche and F. M. Dekking, *Generalized Beatty sequences and complementary triples*
  (Lemma 8)][allouche2019beatty], which proves the result
* [F. Michel Dekking, *The Structure of Base Phi Expansions* (Lemma 5)][dekking2024basephi],
  which restates it in the form the theorem follows
-/

open scoped goldenRatio

namespace MetaMathlibExt

namespace GeneralizedBeattyDiff

open Classical in
-- `⌊(n + 1)φ⌋ - ⌊nφ⌋` is `2` when `n ≥ 1` is of the form `⌊mφ⌋` and `1` otherwise.
private theorem floor_succ_mul_sub (n : ℕ) (hn : 1 ≤ n) :
    ⌊((n : ℝ) + 1) * φ⌋ - ⌊(n : ℝ) * φ⌋ =
      if ∃ m : ℤ, (n : ℤ) = ⌊(m : ℝ) * φ⌋ then 2 else 1 := by
  have hφ := Real.goldenRatio_pos
  have hsq := Real.goldenRatio_sq
  -- `xφ = x + x/φ`, so `⌊xφ⌋ = x + ⌊x/φ⌋` for every natural number `x`.
  have hsplit (x : ℕ) : ⌊(x : ℝ) * φ⌋ = x + ⌊(x : ℝ) / φ⌋ := by
    have hdiv : (x : ℝ) / φ = (x : ℝ) * (φ - 1) := by
      rw [div_eq_iff hφ.ne']
      linear_combination (-(x : ℝ)) * hsq
    rw [hdiv, ← Int.floor_natCast_add]
    congr 1
    ring
  have hn1 : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hn1, hsplit, hsplit]
  push_cast
  set a := ⌊(n : ℝ) / φ⌋ with ha
  set b := ⌊((n : ℝ) + 1) / φ⌋ with hb
  -- `0 ≤ (n + 1)/φ - n/φ = 1/φ < 1`, so `a ≤ b ≤ a + 1`.
  have hinv : 1 / φ < 1 := by
    rw [div_lt_one hφ]
    exact Real.one_lt_goldenRatio
  have hab : a ≤ b := Int.floor_mono (by gcongr; linarith)
  have hba : b ≤ a + 1 := by
    rw [hb, ← Int.floor_add_one]
    apply Int.floor_mono
    rw [add_div]
    linarith [Int.floor_le ((n : ℝ) / φ)]
  have hirr (m : ℤ) (hm : m ≠ 0) (k : ℕ) : (m : ℝ) * φ ≠ k :=
    (Real.goldenRatio_irrational.intCast_mul hm).ne_nat k
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    obtain ⟨hlo, hhi⟩ := Int.floor_eq_iff.mp hm.symm
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hm
      omega
    have hlt : (n : ℝ) < m * φ := lt_of_le_of_ne (by exact_mod_cast hlo) (hirr m hm0 n).symm
    have ham : a < m := Int.floor_lt.mpr (by rw [div_lt_iff₀ hφ]; exact hlt)
    have hmb : m ≤ b := Int.le_floor.mpr (by rw [le_div_iff₀ hφ]; push_cast at hhi; linarith)
    omega
  · have hbeq : b = a := by
      by_contra hne
      apply h
      refine ⟨a + 1, ?_⟩
      have ha0 : 0 ≤ a := Int.floor_nonneg.mpr (by positivity)
      have hlo : (n : ℝ) < ((a + 1 : ℤ) : ℝ) * φ := by
        rw [← div_lt_iff₀ hφ]
        exact_mod_cast Int.lt_floor_add_one ((n : ℝ) / φ)
      have hle : ((a + 1 : ℤ) : ℝ) * φ ≤ (n : ℝ) + 1 := by
        rw [← le_div_iff₀ hφ]
        have : a + 1 ≤ b := by omega
        exact_mod_cast (Int.le_floor.mp this)
      have hlt : ((a + 1 : ℤ) : ℝ) * φ < (n : ℝ) + 1 :=
        lt_of_le_of_ne hle (by exact_mod_cast hirr (a + 1) (by omega) (n + 1))
      symm
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hlt⟩
    omega

end GeneralizedBeattyDiff

open GeneralizedBeattyDiff in
/-- **First differences of a generalized Beatty sequence.** Let $\varphi$ be the golden ratio, for
integers $p, q, r$ let $V(p, q, r)$ be the sequence $n \mapsto p\lfloor n\varphi \rfloor + qn + r$
on the natural numbers, and let $x_0 x_1 x_2 \cdots$ be the infinite Fibonacci word. For all
integers $p, q, r$ and every $n \ge 1$, the difference $V(p, q, r)(n+1) - V(p, q, r)(n)$ equals
$p + q$ if $x_{n-1} = 1$ and $2p + q$ if $x_{n-1} = 0$. Conversely, for all integers $a, b$ and
every sequence $v$ of integers indexed by the natural numbers such that, for every $n \ge 1$,
$v(n+1) - v(n)$ equals $b$ if $x_{n-1} = 1$ and $a$ if $x_{n-1} = 0$, there is an integer $r'$
with $v(n) = V(a - b, 2b - a, r')(n)$ for every $n \ge 1$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Lemma 5 (`integers-2024-A24-lem-5`). -/
public theorem generalizedBeatty_diff_eq_fibInf (p q r : ℤ) :
    (∀ n : ℕ, 1 ≤ n → generalizedBeatty p q r (n + 1) - generalizedBeatty p q r n =
      if fibInf (n - 1) then p + q else 2 * p + q) ∧
    ∀ (a b : ℤ) (v : ℕ → ℤ),
      (∀ n : ℕ, 1 ≤ n → v (n + 1) - v n = if fibInf (n - 1) then b else a) →
        ∃ r' : ℤ, ∀ n : ℕ, 1 ≤ n → v n = generalizedBeatty (a - b) (2 * b - a) r' n := by
  have hfwd (p q r : ℤ) (n : ℕ) (hn : 1 ≤ n) :
      generalizedBeatty p q r (n + 1) - generalizedBeatty p q r n =
        if fibInf (n - 1) then p + q else 2 * p + q := by
    have hdiff : generalizedBeatty p q r (n + 1) - generalizedBeatty p q r n =
        p * (⌊((n : ℝ) + 1) * φ⌋ - ⌊(n : ℝ) * φ⌋) + q := by
      simp only [generalizedBeatty]
      push_cast
      ring
    rw [hdiff, floor_succ_mul_sub n hn]
    have hword := fibonacciWord_beatty_properties.1 n hn
    cases hx : fibInf (n - 1)
    · simp only [hword.mp hx, ↓reduceIte, Bool.false_eq_true]
      ring
    · have hnot : ¬ ∃ m : ℤ, (n : ℤ) = ⌊(m : ℝ) * φ⌋ := fun hm => by
        simp [hword.mpr hm] at hx
      simp only [hnot, ↓reduceIte]
      ring
  refine ⟨hfwd p q r, fun a b v hv => ?_⟩
  refine ⟨v 1 - generalizedBeatty (a - b) (2 * b - a) 0 1, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => simp [generalizedBeatty]
  | succ k hk ih =>
    have hvk := hv k hk
    have hVk := hfwd (a - b) (2 * b - a) (v 1 - generalizedBeatty (a - b) (2 * b - a) 0 1) k hk
    cases hx : fibInf (k - 1) <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] at hvk hVk <;>
      linarith

end MetaMathlibExt
