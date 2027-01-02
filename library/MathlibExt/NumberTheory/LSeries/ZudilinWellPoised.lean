/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Zudilin's well-poised derivative linear forms

Let $q$ and $r$ be positive odd integers with $q \ge r + 4$, and let $h_0; h_1, \dots, h_q$ be
positive integers with $h_1 \le \dots \le h_q < h_0/2$ and
$\sum_{j=1}^{q} h_j \le (q - r) h_0/2$, the setting of the page. Zudilin's well-poised rational
function is

$$R(t) = (h_0 + 2t) \prod_{j=1}^{r}
  \frac{(t + 1)_{h_j - 1}\, (t + h_0 - h_j + 1)_{h_j - 1}}{(h_j - 1)!^2}
  \prod_{j=r+1}^{q} \frac{(h_0 - 2 h_j)!}{(t + h_j)_{h_0 - 2 h_j + 1}},$$

and its derivative series is
$F(\mathbf h) = \frac{1}{(r - 1)!} \sum_{t = 1 - h_1}^{\infty} R^{(r - 1)}(t)$. The
denominator indices are $m_0 = \max\{h_r - 1, h_0 - 2 h_{r+1}\}$ and
$m_j = \max\{m_0, h_0 - h_1 - h_{r+j}\}$ for $1 \le j \le q - r$, and the arithmetic
cancellation factor $\Phi(\mathbf h)$ is a product of prime powers $p^{\nu_p}$ over the primes
$\sqrt{h_0} < p \le m_{q-r}$, the exponent $\nu_p$ being a minimum of floor sums.

## Main definitions

* `ZudilinWellPoised.ratFun`: the rational function $R$.
* `ZudilinWellPoised.linearForm`: the derivative series $F(\mathbf h)$.
* `ZudilinWellPoised.lcmIndexZero`, `ZudilinWellPoised.lcmIndex`: the indices $m_0$ and $m_j$.
* `ZudilinWellPoised.cancellationExponent`: the floor sum $\nu_{k,p}$.
* `ZudilinWellPoised.minCancellationExponent`: its minimum $\nu_p$.
* `ZudilinWellPoised.cancellationFactor`: the factor $\Phi(\mathbf h)$.

## Conventions

The parameters $h_1, h_2, \dots$ form a sequence `h : ℕ → ℕ`, and $h_0$ is a separate argument,
not the value `h 0`. The definitions accept all natural numbers $q$, $r$ and $j$. In the page's
setting they read only $h_1, \dots, h_q$. Outside it they can read other values of `h`: for
$q < r$ the first product of $R$ runs through $h_r$, for $q \le r$ the index $m_0$ reads
$h_{r+1}$, and for $r = 0$ it reads `h 0`. Natural-number subtraction is truncated at $0$, a
quotient is read as $0$ at the poles of $R$, and an infinite sum is read as $0$ when it is not
summable.
-/

@[expose] public section

namespace ZudilinWellPoised

open Finset

/-- **Zudilin's well-poised rational function.** For natural numbers $q$, $r$, $h_0$, a sequence
$h_1, h_2, \dots$ of natural numbers and real $t$,

$$R(t) = (h_0 + 2t) \prod_{j=1}^{r}
  \frac{(t + 1)_{h_j - 1}\, (t + h_0 - h_j + 1)_{h_j - 1}}{(h_j - 1)!^2}
  \prod_{j=r+1}^{q} \frac{(h_0 - 2 h_j)!}{(t + h_j)_{h_0 - 2 h_j + 1}},$$

where $(x)_m = x (x + 1) \cdots (x + m - 1)$ is the Pochhammer symbol (`ascPochhammer`), the
differences $h_j - 1$ and $h_0 - 2 h_j$ of natural numbers are read as $0$ when negative, and the
quotient is read as $0$ at the poles of $R$. The page takes $q$, $r$ positive and odd with
$q \ge r + 4$, so $R$ involves only $h_1, \dots, h_q$. For any natural $q$ and $r$ the first
product runs over $1 \le j \le r$ and the second over $r + 1 \le j \le q$, which is empty when
$q \le r$; for $q < r$, $R$ involves $h_1, \dots, h_r$.

Source: as defined on the repository page
`graph/roadmap/NumberTheory/zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/`
`hypergeometric-linear-forms/zudilin-well-poised-derivative-forms.md`, which credits
[W. Zudilin, *Arithmetic of linear forms involving odd zeta values* (§7–§8, Lemmas
15–19)][zudilin2004arithmetic] (not read; unverified). -/
noncomputable def ratFun (q r h₀ : ℕ) (h : ℕ → ℕ) (t : ℝ) : ℝ :=
  (h₀ + 2 * t) *
    (∏ j ∈ Icc 1 r, (ascPochhammer ℝ (h j - 1)).eval (t + 1) *
      (ascPochhammer ℝ (h j - 1)).eval (t + h₀ - h j + 1) / ((h j - 1).factorial : ℝ) ^ 2) *
    ∏ j ∈ Icc (r + 1) q,
      ((h₀ - 2 * h j).factorial : ℝ) / (ascPochhammer ℝ (h₀ - 2 * h j + 1)).eval (t + h j)

/-- **Zudilin's derivative series.** For natural numbers $q$, $r$, $h_0$ and a sequence
$h_1, h_2, \dots$ of natural numbers,

$$F(\mathbf h) = \frac{1}{(r - 1)!} \sum_{t = 1 - h_1}^{\infty} R^{(r - 1)}(t),$$

the sum running over the integers $t \ge 1 - h_1$, where $R^{(r - 1)}$ is the $(r - 1)$-st
derivative of

$$R(t) = (h_0 + 2t) \prod_{j=1}^{r}
  \frac{(t + 1)_{h_j - 1}\, (t + h_0 - h_j + 1)_{h_j - 1}}{(h_j - 1)!^2}
  \prod_{j=r+1}^{q} \frac{(h_0 - 2 h_j)!}{(t + h_j)_{h_0 - 2 h_j + 1}}$$

(`ZudilinWellPoised.ratFun`), $(x)_m = x (x + 1) \cdots (x + m - 1)$ is the Pochhammer symbol,
differences of natural numbers are read as $0$ when negative, $R$ is read as $0$ at its poles, and
the sum is read as $0$ when the series is not summable. The page takes $q$, $r$ positive and odd
with $q \ge r + 4$. For $r = 0$ the difference $r - 1$ is read as $0$, and for $q < r$ the
function $R$ involves $h_1, \dots, h_r$ (`ZudilinWellPoised.ratFun`).

Source: as defined on the repository page
`graph/roadmap/NumberTheory/zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/`
`hypergeometric-linear-forms/zudilin-well-poised-derivative-forms.md`, which credits
[W. Zudilin, *Arithmetic of linear forms involving odd zeta values* (§7–§8, Lemmas
15–19)][zudilin2004arithmetic] (not read; unverified). -/
noncomputable def linearForm (q r h₀ : ℕ) (h : ℕ → ℕ) : ℝ :=
  1 / ((r - 1).factorial : ℝ) *
    ∑' n : ℕ, iteratedDeriv (r - 1) (ratFun q r h₀ h) ((n : ℝ) + 1 - h 1)

/-- **Zudilin's first denominator index.** For a positive integer $r$ (the page's $r$ is positive
and odd), a natural number $h_0$ and a sequence $h_1, h_2, \dots$ of natural numbers,
$m_0 = \max\{h_r - 1, h_0 - 2 h_{r+1}\}$, the differences being read as $0$ when negative. For
$r = 0$ the definition reads the value `h 0` of the sequence, not the separate argument $h_0$, in
place of $h_r$. This index is `lcmIndexZero r h₀ h`; it is in general not
`lcmIndex r h₀ h 0`.

Source: as defined on the repository page
`graph/roadmap/NumberTheory/zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/`
`hypergeometric-linear-forms/zudilin-well-poised-derivative-forms.md`, which credits
[W. Zudilin, *Arithmetic of linear forms involving odd zeta values* (§7–§8, Lemmas
15–19)][zudilin2004arithmetic] (not read; unverified). -/
def lcmIndexZero (r h₀ : ℕ) (h : ℕ → ℕ) : ℕ :=
  max (h r - 1) (h₀ - 2 * h (r + 1))

/-- **Zudilin's denominator indices.** For positive integers $r$ and $j$, a natural number $h_0$
and a sequence $h_1, h_2, \dots$ of natural numbers, $m_j = \max\{m_0, h_0 - h_1 - h_{r+j}\}$
with $m_0 = \max\{h_r - 1, h_0 - 2 h_{r+1}\}$ (`ZudilinWellPoised.lcmIndexZero`), the
differences being read as $0$ when negative. The page's statement uses the indices
$1 \le j \le q - r$. For $j = 0$ the definition gives $\max\{m_0, h_0 - h_1 - h_r\}$, which is
in general not $m_0$, and for $r = 0$ the index $m_0$ reads the value `h 0` of the sequence.

Source: as defined on the repository page
`graph/roadmap/NumberTheory/zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/`
`hypergeometric-linear-forms/zudilin-well-poised-derivative-forms.md`, which credits
[W. Zudilin, *Arithmetic of linear forms involving odd zeta values* (§7–§8, Lemmas
15–19)][zudilin2004arithmetic] (not read; unverified). -/
def lcmIndex (r h₀ : ℕ) (h : ℕ → ℕ) (j : ℕ) : ℕ :=
  max (lcmIndexZero r h₀ h) (h₀ - h 1 - h (r + j))

/-- **Zudilin's cancellation floor sum.** For natural numbers $q$, $r$, $h_0$, $p$, a sequence
$h_1, h_2, \dots$ of natural numbers and an integer $k$,

$$\nu_{k, p} = \sum_{j=1}^{r} \left(\left\lfloor \frac{k - 1}{p} \right\rfloor
  + \left\lfloor \frac{h_0 - k - 1}{p} \right\rfloor - \left\lfloor \frac{k - h_j}{p} \right\rfloor
  - \left\lfloor \frac{h_0 - h_j - k}{p} \right\rfloor
  - 2\left\lfloor \frac{h_j - 1}{p} \right\rfloor\right)
  + \sum_{j=r+1}^{q} \left(\left\lfloor \frac{h_0 - 2 h_j}{p} \right\rfloor
  - \left\lfloor \frac{k - h_j}{p} \right\rfloor
  - \left\lfloor \frac{h_0 - h_j - k}{p} \right\rfloor\right),$$

where $\lfloor u \rfloor$ is the greatest integer at most $u$, the differences are taken in the
integers and the quotients in the reals (a quotient by $p = 0$ is read as $0$). The page's
statement uses it for primes $p$ with $\sqrt{h_0} < p \le m_{q-r}$ and integers $k$ with
$h_{r+1} \le k \le h_0 - h_{r+1}$.

Source: as defined on the repository page
`graph/roadmap/NumberTheory/zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/`
`hypergeometric-linear-forms/zudilin-well-poised-derivative-forms.md`, which credits
[W. Zudilin, *Arithmetic of linear forms involving odd zeta values* (§7–§8, Lemmas
15–19, eq. (8.8)–(8.9))][zudilin2004arithmetic] (not read; unverified). -/
noncomputable def cancellationExponent (q r h₀ : ℕ) (h : ℕ → ℕ) (k : ℤ) (p : ℕ) : ℤ :=
  (∑ j ∈ Icc 1 r,
      (⌊((k - 1 : ℤ) : ℝ) / p⌋ + ⌊((h₀ - k - 1 : ℤ) : ℝ) / p⌋ - ⌊((k - h j : ℤ) : ℝ) / p⌋ -
        ⌊((h₀ - h j - k : ℤ) : ℝ) / p⌋ - 2 * ⌊((h j - 1 : ℤ) : ℝ) / p⌋)) +
    ∑ j ∈ Icc (r + 1) q,
      (⌊((h₀ - 2 * h j : ℤ) : ℝ) / p⌋ - ⌊((k - h j : ℤ) : ℝ) / p⌋ -
        ⌊((h₀ - h j - k : ℤ) : ℝ) / p⌋)

/-- **Zudilin's cancellation exponent.** For natural numbers $q$, $r$, $h_0$, $p$ and a sequence
$h_1, h_2, \dots$ of natural numbers,

$$\nu_p = \min_{h_{r+1} \le k \le h_0 - h_{r+1}} \nu_{k, p}$$

over the integers $k$ in that range, read as $0$ when the range is empty, where

$$\nu_{k, p} = \sum_{j=1}^{r} \left(\left\lfloor \frac{k - 1}{p} \right\rfloor
  + \left\lfloor \frac{h_0 - k - 1}{p} \right\rfloor - \left\lfloor \frac{k - h_j}{p} \right\rfloor
  - \left\lfloor \frac{h_0 - h_j - k}{p} \right\rfloor
  - 2\left\lfloor \frac{h_j - 1}{p} \right\rfloor\right)
  + \sum_{j=r+1}^{q} \left(\left\lfloor \frac{h_0 - 2 h_j}{p} \right\rfloor
  - \left\lfloor \frac{k - h_j}{p} \right\rfloor
  - \left\lfloor \frac{h_0 - h_j - k}{p} \right\rfloor\right)$$

(`ZudilinWellPoised.cancellationExponent`), $\lfloor u \rfloor$ being the greatest integer at
most $u$. The page's statement uses it for primes $p$ with $\sqrt{h_0} < p \le m_{q-r}$.

Source: as defined on the repository page
`graph/roadmap/NumberTheory/zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/`
`hypergeometric-linear-forms/zudilin-well-poised-derivative-forms.md`, which credits
[W. Zudilin, *Arithmetic of linear forms involving odd zeta values* (§7–§8, Lemmas
15–19, eq. (8.8)–(8.9))][zudilin2004arithmetic] (not read; unverified). -/
noncomputable def minCancellationExponent (q r h₀ : ℕ) (h : ℕ → ℕ) (p : ℕ) : ℤ :=
  ⨅ k : Icc (h (r + 1) : ℤ) (h₀ - h (r + 1)), cancellationExponent q r h₀ h k p

open scoped Classical in
/-- **Zudilin's arithmetic cancellation factor.** For natural numbers $q \ge r$ (the page takes
$q$, $r$ positive and odd with $q \ge r + 4$), $h_0$ and a sequence $h_1, h_2, \dots$ of natural
numbers,

$$\Phi(\mathbf h) = \prod_{\sqrt{h_0} < p \le m_{q-r}} p^{\nu_p},$$

the product running over the primes $p$ in that range (an empty product is $1$), where
$m_{q-r} = \max\{m_0, h_0 - h_1 - h_q\}$ with $m_0 = \max\{h_r - 1, h_0 - 2 h_{r+1}\}$
(`ZudilinWellPoised.lcmIndex`), and
$\nu_p = \min_{h_{r+1} \le k \le h_0 - h_{r+1}} \nu_{k, p}$
(`ZudilinWellPoised.minCancellationExponent`) with

$$\nu_{k, p} = \sum_{j=1}^{r} \left(\left\lfloor \frac{k - 1}{p} \right\rfloor
  + \left\lfloor \frac{h_0 - k - 1}{p} \right\rfloor - \left\lfloor \frac{k - h_j}{p} \right\rfloor
  - \left\lfloor \frac{h_0 - h_j - k}{p} \right\rfloor
  - 2\left\lfloor \frac{h_j - 1}{p} \right\rfloor\right)
  + \sum_{j=r+1}^{q} \left(\left\lfloor \frac{h_0 - 2 h_j}{p} \right\rfloor
  - \left\lfloor \frac{k - h_j}{p} \right\rfloor
  - \left\lfloor \frac{h_0 - h_j - k}{p} \right\rfloor\right).$$

Differences of natural numbers in $m_0$ and $m_{q-r}$ are read as $0$ when negative. For $q < r$
the natural-number difference $q - r$ is $0$, so the cutoff is `lcmIndex r h₀ h 0`, that is
$\max\{m_0, h_0 - h_1 - h_r\}$, rather than $\max\{m_0, h_0 - h_1 - h_q\}$.

Source: as defined on the repository page
`graph/roadmap/NumberTheory/zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/`
`hypergeometric-linear-forms/zudilin-well-poised-derivative-forms.md`, which credits
[W. Zudilin, *Arithmetic of linear forms involving odd zeta values* (§7–§8, Lemmas
15–19, eq. (8.8)–(8.9))][zudilin2004arithmetic] (not read; unverified). -/
noncomputable def cancellationFactor (q r h₀ : ℕ) (h : ℕ → ℕ) : ℝ :=
  ∏ p ∈ (Icc 1 (lcmIndex r h₀ h (q - r))).filter (fun p : ℕ => p.Prime ∧ √(h₀ : ℝ) < p),
    (p : ℝ) ^ minCancellationExponent q r h₀ h p

end ZudilinWellPoised
