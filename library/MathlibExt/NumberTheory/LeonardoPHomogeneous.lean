/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LeonardoP

/-!
# Homogeneous recurrence for the Leonardo $p$-numbers

For $p \ge 1$, the inhomogeneous recurrences at $n$ and $n-p$ yield a homogeneous
recurrence for $n \ge 2p+1$. The initial values are $1$ at indices $0 \le i \le p$,
and increase by $p+1$ at indices $p+j$ for $1 \le j \le p$.

## References

* Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo $p$-Numbers and
  Lucas-Leonardo $p$-Numbers*, INTEGERS 25 (2025), Article A57, pp. 1–17,
  Proposition 2 (pp. 5–6), https://math.colgate.edu/~integers/z57/z57.pdf.
* Elif Tan and Ho-Hon Leung, *On Leonardo $p$-Numbers*, INTEGERS 23 (2023),
  Article A7, pp. 1–11, Section 2 (p. 3), https://math.colgate.edu/~integers/x7/x7.pdf.
-/

public section

namespace MetaMathlibExt

open MathlibExt.NumberTheory.LeonardoPWanted

/-- **Homogeneous recurrence for the Leonardo $p$-numbers.** Let $p \ge 1$ and write
$\mathcal{L}_{p,n}$ for the Leonardo $p$-number $\mathcal{L}_{p,p}(n)$, the generalized Leonardo
$p$-number with $k = p$. Then $\mathcal{L}_{p,n} = \mathcal{L}_{p,n-1} + \mathcal{L}_{p,n-p} -
\mathcal{L}_{p,n-2p-1}$ for every $n \ge 2p + 1$, $\mathcal{L}_{p,i} = 1$ for every $i \le p$,
and $\mathcal{L}_{p,p+j} = (j + 1) + jp$ for every $j$ with $1 \le j \le p$.

Source: Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo `p`-Numbers and
Lucas-Leonardo `p`-Numbers*, INTEGERS 25 (2025), Article A57, Proposition 2. -/
theorem leonardoPK_self_homogeneous (p : ℕ) (hp : 1 ≤ p) :
    (∀ n, 2 * p + 1 ≤ n →
      leonardoPK p p n =
        leonardoPK p p (n - 1) + leonardoPK p p (n - p) - leonardoPK p p (n - 2 * p - 1)) ∧
    (∀ i, i ≤ p → leonardoPK p p i = 1) ∧
    (∀ j, 1 ≤ j → j ≤ p → leonardoPK p p (p + j) = (j : ℤ) + 1 + j * p) := by
  refine ⟨?_, leonardoPK_of_le p p, ?_⟩
  · intro n hn
    have hAtN := leonardoPK_recurrence p p (n - p - 1)
    have hAtSub := leonardoPK_recurrence p p (n - 2 * p - 1)
    rw [show p + (n - p - 1) + 1 = n by omega,
      show p + (n - p - 1) = n - 1 by omega] at hAtN
    rw [show p + (n - 2 * p - 1) + 1 = n - p by omega,
      show p + (n - 2 * p - 1) = n - p - 1 by omega] at hAtSub
    omega
  · intro j hj hjp
    induction j, hj using Nat.le_induction with
    | base =>
      simpa [leonardoPK_of_le p p p le_rfl, leonardoPK_of_le p p 0 (Nat.le_of_lt hp)] using
        leonardoPK_recurrence p p 0
    | succ j _ ih =>
      rw [Nat.add_succ, leonardoPK_recurrence, leonardoPK_of_le p p j (by omega),
        ih (by omega), Nat.cast_succ, add_mul, one_mul]
      omega

end MetaMathlibExt
