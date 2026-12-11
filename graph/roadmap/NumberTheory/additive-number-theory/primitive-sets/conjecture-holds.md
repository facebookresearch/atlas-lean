# Erdős Problem 1196 on primitive sets

There is a function $o : \mathbb{N} \to \mathbb{R}$
with $o(x) \to 0$ as $x \to \infty$ such that for every natural number $x > 0$ and every
primitive set $A$ of natural numbers contained in $[x, \infty)$, the series
$\sum_{a \in A} \frac{1}{a \log a}$ is summable and $\sum_{a \in A} \frac{1}{a \log a} < 1 + o(x)$.
Here a set of natural numbers is primitive if no element divides a different element, and the
term for $a = 1$, where $\log a = 0$, is taken to be $0$.

## Remarks

**The source's claims beyond the statement above.**

Alexeev, Barreto, Li, Lichtman, Price, Shah, Tang and Tao, arXiv:2605.00301v1 (submitted 1 May 2026), Theorem 1.1: "If $A$ is a primitive set contained in $[x, \infty)$ for some $x \ge 2$, then $f(A) \le 1 + O\left(\frac{1}{\log x}\right)$" (display set inline).

Alexeev, Barreto, Li, Lichtman, Price, Shah, Tang and Tao, arXiv:2605.00301v1 (submitted 1 May 2026), Section 1, the display before Eq. (1.1) and Eq. (1.1): "If we exclude the degenerate case $A = \{1\}$, it is natural to measure the size of such sets by the doubly logarithmic size $f(A) := \sum_{a \in A} \nu_0(a)$" (display set inline), "where $\nu_0: \mathbb{N}_{\ge 1} \to [0, +\infty)$ is the doubly harmonic weight $\nu_0(a) := \frac{\mathrm{d}}{\mathrm{d}a}(\log \log a) = \frac{1}{a \log a}$" (display set inline).

The source is an unrefereed preprint.

## Sources

- T. F. Bloom, Erdős Problem #1196, https://www.erdosproblems.com/1196 (listed as "proved (Lean)" in teorth/erdosproblems, data/problems.yaml at commit bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 8 December 2026).
- Boris Alexeev, Kevin Barreto, Yanyang Li, Jared Duker Lichtman, Liam Price, Jibran Iqbal Shah, Quanyu Tang, and Terence Tao, *Primitive sets and von Mangoldt chains: Erdős Problem #1196 and beyond*, arXiv:2605.00301 (2026), https://arxiv.org/abs/2605.00301.
