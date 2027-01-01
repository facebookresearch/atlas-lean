/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.LSeries.ZudilinWellPoised

/-!
# Zudilin's well-poised derivative linear forms in odd zeta values

This module states `ZudilinWellPoised.exists_int_lcmUpto_mul_linearForm_eq`: for positive odd
integers $q \ge r + 4$ and positive integers $h_0; h_1, \dots, h_q$ with
$h_1 \le \dots \le h_q < h_0/2$ and $\sum_{j=1}^{q} h_j \le (q - r) h_0/2$, the derivative series
$F(\mathbf h)$ times $D_{m_1}^r D_{m_2} \cdots D_{m_{q-r}}\, \Phi(\mathbf h)^{-1}$ is an integer
linear form in $1, \zeta(r + 2), \zeta(r + 4), \dots, \zeta(q - 2)$.
-/

@[expose] public section

namespace ZudilinWellPoised

open Finset

/-- **Zudilin's well-poised derivative linear forms in odd zeta values.** Let $q$ and $r$ be
positive odd integers with $q \ge r + 4$, and let $\mathbf h = (h_0; h_1, \dots, h_q)$ be positive
integers satisfying $h_1 \le h_2 \le \dots \le h_q < \frac{1}{2} h_0$ and
$\sum_{j=1}^{q} h_j \le \frac{q - r}{2} h_0$. Let

$$R(t) = (h_0 + 2t) \prod_{j=1}^{r}
  \frac{(t + 1)_{h_j - 1}\, (t + h_0 - h_j + 1)_{h_j - 1}}{(h_j - 1)!^2}
  \prod_{j=r+1}^{q} \frac{(h_0 - 2 h_j)!}{(t + h_j)_{h_0 - 2 h_j + 1}},$$

with $(x)_m = x (x + 1) \cdots (x + m - 1)$, and
$F(\mathbf h) = \frac{1}{(r - 1)!} \sum_{t = 1 - h_1}^{\infty} R^{(r - 1)}(t)$
(`ZudilinWellPoised.ratFun`, `ZudilinWellPoised.linearForm`). Let
$m_0 = \max\{h_r - 1, h_0 - 2 h_{r+1}\}$ and $m_j = \max\{m_0, h_0 - h_1 - h_{r+j}\}$ for
$1 \le j \le q - r$ (`ZudilinWellPoised.lcmIndex`). For each prime $p$ with
$\sqrt{h_0} < p \le m_{q-r}$, let $\nu_p$ be the minimum over the integers $k$ with
$h_{r+1} \le k \le h_0 - h_{r+1}$ of

$$\nu_{k, p} = \sum_{j=1}^{r} \left(\left\lfloor \frac{k - 1}{p} \right\rfloor
  + \left\lfloor \frac{h_0 - k - 1}{p} \right\rfloor - \left\lfloor \frac{k - h_j}{p} \right\rfloor
  - \left\lfloor \frac{h_0 - h_j - k}{p} \right\rfloor
  - 2\left\lfloor \frac{h_j - 1}{p} \right\rfloor\right)
  + \sum_{j=r+1}^{q} \left(\left\lfloor \frac{h_0 - 2 h_j}{p} \right\rfloor
  - \left\lfloor \frac{k - h_j}{p} \right\rfloor
  - \left\lfloor \frac{h_0 - h_j - k}{p} \right\rfloor\right),$$

and let $\Phi(\mathbf h) = \prod_{\sqrt{h_0} < p \le m_{q-r}} p^{\nu_p}$
(`ZudilinWellPoised.cancellationFactor`). Then

$$D_{m_1}^r D_{m_2} \cdots D_{m_{q-r}}\, \Phi(\mathbf h)^{-1}\, F(\mathbf h) \in
  \mathbb{Z}\zeta(q - 2) + \mathbb{Z}\zeta(q - 4) + \dots + \mathbb{Z}\zeta(r + 2) + \mathbb{Z},$$

where $D_m = \operatorname{lcm}\{1, \dots, m\}$ (`Nat.lcmUpto`) and $\zeta(s)$ is the real part
of Mathlib's `riemannZeta s`. In particular, for $r = 3$ these are rational linear forms in
$1, \zeta(5), \zeta(7), \dots, \zeta(q - 2)$, without $\zeta(3)$.

Source: as stated on the repository page
`graph/roadmap/NumberTheory/zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/`
`hypergeometric-linear-forms/zudilin-well-poised-derivative-forms.md`, which credits
[W. Zudilin, *Arithmetic of linear forms involving odd zeta values* (§7–§8, Lemmas
15–19)][zudilin2004arithmetic] (not read; unverified) and [W. Zudilin, *One of the numbers
$\zeta(5)$, $\zeta(7)$, $\zeta(9)$, $\zeta(11)$ is irrational*][zudilin2001one] (not read;
unverified). -/
public theorem_wanted exists_int_lcmUpto_mul_linearForm_eq {q r h₀ : ℕ} {h : ℕ → ℕ}
    (hq : Odd q) (hr : Odd r) (hqr : r + 4 ≤ q) (hh₀ : 0 < h₀) (hh : ∀ j ∈ Icc 1 q, 0 < h j)
    (hmono : MonotoneOn h (Set.Icc 1 q)) (hlt : 2 * h q < h₀)
    (hsum : ∑ j ∈ Icc 1 q, h j ≤ (q - r) / 2 * h₀) :
    ∃ (a : ℕ → ℤ) (b : ℤ),
      (Nat.lcmUpto (lcmIndex r h₀ h 1) : ℝ) ^ r *
          (∏ j ∈ Icc 2 (q - r), (Nat.lcmUpto (lcmIndex r h₀ h j) : ℝ)) *
          (cancellationFactor q r h₀ h)⁻¹ * linearForm q r h₀ h =
        ∑ i ∈ Icc 1 ((q - r) / 2 - 1), (a i : ℝ) * (riemannZeta ((r + 2 * i : ℕ) : ℂ)).re + b

end ZudilinWellPoised
