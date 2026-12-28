/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PadovanPerrinRho
public import MathlibExt.NumberTheory.GeneralizedPadovanPerrinModelPadovanPerrinFundamentalEqShift

/-!
# Padovan–Perrin fundamental sequences as finite binomial sums

Recurrence uniqueness identifies the last fundamental sequence with the shifted rho model,
and the established fundamental-system shift supplies the remaining formulas.
Source: Spreafico, Rachidi and Catarino, INTEGERS 24 (2024), Article A49, Propositions 4, 5 and 9.
-/

@[expose] public section

namespace MetaMathlibExt

variable {R : Type*}

/-- Let $R$ be a commutative semiring, $k_1,k_2\in R$, and $p,s$ natural numbers with $s\ge 1$.
For every natural number $n$, the last fundamental solution of the Padovan–Perrin recurrence
satisfies $v^{(s+p)}_n=\rho(n+1,s+p)$. -/
theorem padovanPerrinFundamental_last_eq_rho_all [CommSemiring R] (k₁ k₂ : R) (p s : ℕ)
    (hs : 0 < s) (n : ℕ) :
    padovanPerrinFundamental k₁ k₂ p s (s + p) n =
      padovanPerrinRho k₁ k₂ p s (n + 1) := by
  have hrho : (padovanPerrinRecurrence k₁ k₂ p s).IsSolution
      (fun n => padovanPerrinRho k₁ k₂ p s (n + 1)) := by
    apply (padovanPerrinRecurrence_isSolution_iff k₁ k₂ p s hs _).mpr
    intro n
    exact padovanPerrinRho_add_succ k₁ k₂ p s n hs
  have he := ((padovanPerrinRecurrence k₁ k₂ p s).eq_iff_eqOn_range_order _ _
    (padovanPerrinFundamental_isSolution k₁ k₂ p s (s + p)) hrho).mpr (by
      intro m hm
      have hm : m < s + p := Finset.mem_range.mp hm
      change padovanPerrinFundamental k₁ k₂ p s (s + p) m = _
      rw [padovanPerrinFundamental_of_lt _ _ _ _ _ _ hm]
      change (if m + 1 = s + p then 1 else 0) = padovanPerrinRho k₁ k₂ p s (m + 1)
      by_cases h : m + 1 = s + p
      · rw [ite_eq_left h, h, padovanPerrinRho_self k₁ k₂ p s hs]
      · rw [ite_eq_right h, padovanPerrinRho_of_lt k₁ k₂ p s (m + 1) (by omega)])
  exact congrFun he n

/-- **The last generalized Padovan–Perrin fundamental sequence is a shifted ρ.** Let $R$ be a
commutative semiring, $k_1, k_2 \in R$, and $p, s \ge 1$. Write $v^{(s+p)}$ for the $(s+p)$-th
sequence of the Fibonacci fundamental system of the $([k]; p; s)$-Padovan–Perrin recurrence and
$\rho(m, s+p)$ for the Padovan–Perrin coefficient. Then $v^{(s+p)}_n = \rho(n + 1, s + p)$ for
every $n \ge s + p$.

Here $\rho(m, s+p)$ sums over $a, b \ge 0$ with $sa + (s+p)b = m - (s+p)$, the constraint of
formula (12). With the printed constraint $m - (s + p - 1)$ the identity fails, e.g. for
$k_1 = k_2 = 1$, $p = 1$, $s = 2$, $n = 3$, where $v^{(3)}_3 = 0$ but the printed
$\rho(4, 3)$ is $1$.

Source: Elen Viviani Pereira Spreafico, Mustapha Rachidi, and Paula Maria Machado Cruz Catarino,
*On a Model of (k;p;s)-Generalized Padovan-Perrin and Fibonacci Fundamental System*, INTEGERS 24
(2024), Article A49, Proposition 4 (`integers-2024-A49-prop-4`). -/
theorem padovanPerrinFundamental_last_eq_rho [CommSemiring R] (k₁ k₂ : R) (p s : ℕ)
    (hp : 0 < p) (hs : 0 < s) (n : ℕ) (hn : s + p ≤ n) :
    padovanPerrinFundamental k₁ k₂ p s (s + p) n = padovanPerrinRho k₁ k₂ p s (n + 1) := by
  have _ := hp
  have _ := hn
  exact padovanPerrinFundamental_last_eq_rho_all k₁ k₂ p s hs n

/-- **Fundamental Padovan–Perrin solutions as shifted coefficients $\rho$.** Let $R$ be a
commutative ring, let $k_1, k_2 \in R$, let $p \ge 1$ and $s$ be natural numbers, and let $j$
satisfy $p + 1 \le j \le s + p - 1$. For $1 \le \ell \le s + p$ let $v^{(\ell)}$ be the solution of
the $([k]; p; s)$-Padovan–Perrin recurrence with $v^{(\ell)}(m) = 1$ if $m + 1 = \ell$ and
$v^{(\ell)}(m) = 0$ otherwise, for $0 \le m < s + p$. Let $\rho(N, s + p)$ be the Padovan–Perrin
coefficient: $0$ for $N < s + p$, and for $N \ge s + p$ the sum of $\binom{a+b}{a} k_1^a k_2^b$
over all $a, b \ge 0$ with $s a + (s + p) b = N - (s + p)$. Then for every $n \ge 0$,
$$v^{(j)}(n) = v^{(s+p)}(n + s + p - j) = \rho(n + s + p - j + 1, s + p).$$

The paper's second clause $v^{(j)}(n) = k_2\,\rho(n + j + 1, s + p)$ for $1 \le j \le p$ is
omitted: it fails for $k_1 = 1$, $k_2 = 2$, $p = 1$, $s = 2$, $j = 1$, $n = 0$, where
$v^{(1)}(0) = 1$ but $2\rho(2, 3) = 0$.

Source: Elen Viviani Pereira Spreafico, Mustapha Rachidi, and Paula Maria Machado Cruz Catarino,
*On a Model of (k;p;s)-Generalized Padovan-Perrin and Fibonacci Fundamental System*, INTEGERS 24
(2024), Article A49, Proposition 5 (`integers-2024-A49-prop-5`). -/
theorem padovanPerrinFundamental_eq_rho [CommRing R] (k₁ k₂ : R) (p s j : ℕ)
    (hp : 0 < p) (hpj : p + 1 ≤ j) (hjs : j ≤ s + p - 1) (n : ℕ) :
    padovanPerrinFundamental k₁ k₂ p s j n =
        padovanPerrinFundamental k₁ k₂ p s (s + p) (n + (s + p) - j) ∧
      padovanPerrinFundamental k₁ k₂ p s (s + p) (n + (s + p) - j) =
        padovanPerrinRho k₁ k₂ p s (n + (s + p) - j + 1) := by
  have hs : 0 < s := by omega
  exact ⟨(padovanPerrinFundamental_eq_shift k₁ k₂ p s j hp hpj hjs).1 n,
    padovanPerrinFundamental_last_eq_rho_all k₁ k₂ p s hs _⟩

/-- **Fundamental $k$-Padovan–Perrin solutions as coefficients $\rho$.** Let $R$ be a commutative
ring and $k \in R$, and take the Padovan–Perrin recurrence with $k_1 = 1$, $k_2 = k$, $p = 1$,
$s = 2$, that is, $v(n + 3) = v(n + 1) + k\,v(n)$. Let $v^{(2)}$ and $v^{(3)}$ be its solutions
with initial values $(v^{(2)}(0), v^{(2)}(1), v^{(2)}(2)) = (0, 1, 0)$ and
$(v^{(3)}(0), v^{(3)}(1), v^{(3)}(2)) = (0, 0, 1)$. Let $\rho(m) = \rho(m, 3)$ be the
Padovan–Perrin coefficient for these parameters: $\rho(m) = 0$ for $m < 3$, and for $m \ge 3$ it
is the sum of $\binom{a+b}{a} k^b$ over all $a, b \ge 0$ with $2a + 3b = m - 3$. Then for every
$n \ge 0$, $v^{(3)}(n) = \rho(n + 1)$ and $v^{(2)}(n) = \rho(n + 2)$.

The paper's third formula $v^{(1)}(n) = k\,\rho(n + 2)$, for the solution $v^{(1)}$ with initial
values $(1, 0, 0)$, is omitted: it fails for $k = 2$, $n = 0$ ($v^{(1)}(0) = 1$, $2\rho(2) = 0$).
The paper takes $k \ge 2$ an integer.

Source: Elen Viviani Pereira Spreafico, Mustapha Rachidi, and Paula Maria Machado Cruz Catarino,
*On a Model of (k;p;s)-Generalized Padovan-Perrin and Fibonacci Fundamental System*, INTEGERS 24
(2024), Article A49, Proposition 9 (`integers-2024-A49-prop-9`). -/
theorem kPadovanPerrinFundamental_eq_rho [CommRing R] (k : R) (n : ℕ) :
    padovanPerrinFundamental 1 k 1 2 3 n = padovanPerrinRho 1 k 1 2 (n + 1) ∧
      padovanPerrinFundamental 1 k 1 2 2 n = padovanPerrinRho 1 k 1 2 (n + 2) := by
  exact ⟨padovanPerrinFundamental_last_eq_rho_all 1 k 1 2 (by omega) n,
    (padovanPerrinFundamental_eq_rho 1 k 1 2 2 (by omega) (by omega) (by omega) n).1.trans
      (by simpa [Nat.add_sub_assoc] using
        padovanPerrinFundamental_last_eq_rho_all 1 k 1 2 (by omega) (n + 1))⟩

end MetaMathlibExt
