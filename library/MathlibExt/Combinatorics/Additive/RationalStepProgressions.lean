/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RealProgressionFinsetFacts
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTD

/-!
# Separated arithmetic progressions with rational step

For Lemma 10, write the initial interval as a unit-step progression and apply
`not_isMSTDSet_union_two_ap`, the general separated case of Theorem 1. The positivity of the
rational step `d = s + p/q` (`0 < p < q`) and the strict gap `x > n - 1` suffice, without
nonintegrality, coprimality, or length restrictions. Lemmas 5 and 6 are the cases of a natural
number `x ≥ n + 1`; their coprimality, length, and step-size hypotheses are not needed.

## References

* Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions with
  Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, pp. 1–24,
  Theorem 1 (p. 4) and Lemma 10 (p. 12).
  https://math.colgate.edu/~integers/aa58/aa58.pdf
-/

namespace MetaMathlibExt

/-- **An interval and a later rational-step progression are not MSTD.** Let $n \ge 3$ and $m$ be
natural numbers, let $x > n - 1$ be a real number, and let $d = s + p/q$, where $s, p, q$ are
natural numbers with $0 < p < q$. Write $I_n = \{0, 1, \dots, n - 1\}$ and
$J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$. Then $I_n \cup J(x, m, d)$ is not an MSTD set.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 10
(`integers-2026-A58-lem-10`). -/
public theorem not_isMSTDSet_intervalAP_real_rat_diff_of_forall_not_nat (n m : ℕ) (x d : ℝ)
    (hn : 3 ≤ n)
    (s p q : ℕ) (hp : 0 < p) (hpq : p < q)
    (hd : d = s + (p : ℝ) / q)
    (hx : (n : ℝ) - 1 < x) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet x m d) := by
  have hdpos : 0 < d := by
    rw [hd]
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (div_pos
      (by exact_mod_cast hp) (by exact_mod_cast hp.trans hpq))
  have hn₁ : 1 ≤ n := by omega
  have hgap : 0 + ((n - 1 : ℕ) : ℝ) * 1 < x := by
    simpa only [Nat.cast_sub hn₁, Nat.cast_one, mul_one, zero_add] using hx
  convert not_isMSTDSet_union_two_ap 0 x 1 d (n - 1) m zero_lt_one hdpos hgap using 3
  ext y
  simp only [mem_realIntervalSet, mem_realAPSet_iff, mul_one, zero_add,
    show ∀ i : ℕ, i ≤ n - 1 ↔ i < n from fun i => by omega]

/-- **An interval and a later natural-start progression with few terms or large step are not MSTD.**
Let $n \ge 3$, $m$ and $x$ be natural numbers with $x \ge n + 1$, and let $d = s + p/q$, where
$s, p, q$ are natural numbers with $0 < p < q$ and $\gcd(p, q) = 1$. Suppose that either
$2 \le m \le q - 1$, or $m \ge q$ and $qd > n - 1$. Write $I_n = \{0, 1, \dots, n - 1\}$ and
$J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$. Then $I_n \cup J(x, m, d)$ is not an MSTD set.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 5
(`integers-2026-A58-lem-5`). -/
public theorem not_isMSTDSet_intervalAP_rat_diff (n m x : ℕ) (d : ℝ) (hn : 3 ≤ n) (s p q : ℕ)
    (hp : 0 < p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hd : d = s + (p : ℝ) / q)
    (hx : n + 1 ≤ x) (hm : (2 ≤ m ∧ m ≤ q - 1) ∨ (q ≤ m ∧ (n : ℝ) - 1 < q * d)) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet (x : ℝ) m d) := by
  -- Separation suffices; the other assumptions retain the statement of Lemma 5.
  have _ := And.intro hcop hm
  have hx' : (n : ℝ) + 1 ≤ x := by exact_mod_cast hx
  exact not_isMSTDSet_intervalAP_real_rat_diff_of_forall_not_nat n m x d hn s p q hp hpq hd
    (by linarith)

/-- **An interval and a later progression with natural start and small step are not MSTD.** Let
$n \ge 3$, $m$ and $x$ be natural numbers with $x \ge n + 1$, and let $d = s + p/q$, where
$s, p, q$ are natural numbers with $0 < p < q$ and $\gcd(p, q) = 1$. Suppose that $m \ge q$ and
$qd \le n - 1$. Write $I_n = \{0, 1, \dots, n - 1\}$ and
$J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$. Then $I_n \cup J(x, m, d)$ is not an MSTD set.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 6
(`integers-2026-A58-lem-6`). -/
public theorem not_isMSTDSet_intervalAP_rat_diff_of_le (n m x : ℕ) (d : ℝ) (hn : 3 ≤ n)
    (s p q : ℕ) (hp : 0 < p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hd : d = s + (p : ℝ) / q)
    (hqd : q * d ≤ (n : ℝ) - 1) (hx : n + 1 ≤ x) (hm : q ≤ m) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet (x : ℝ) m d) := by
  -- Separation suffices; the other assumptions retain the statement of Lemma 6.
  have _ := And.intro hcop (And.intro hqd hm)
  have hx' : (n : ℝ) + 1 ≤ x := by exact_mod_cast hx
  exact not_isMSTDSet_intervalAP_real_rat_diff_of_forall_not_nat n m x d hn s p q hp hpq hd
    (by linarith)

end MetaMathlibExt
