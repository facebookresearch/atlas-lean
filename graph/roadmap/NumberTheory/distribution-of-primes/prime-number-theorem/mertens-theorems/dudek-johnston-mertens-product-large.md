# Dudek–Johnston bounds for the reciprocal Mertens product

Let $\gamma$ be the Euler–Mascheroni constant and $\log$ the natural logarithm.
For every real $x \ge e^{22}$, the product over primes $p \le x$ satisfies

$$
\frac{e^\gamma \log x}{1 + 0.841/(\log x)^3}
\le \prod_{p \le x} \left(1 - \frac{1}{p}\right)^{-1}
\le \frac{e^\gamma \log x}{1 - 0.841/(\log x)^3}.
$$

## Depends on

- [Prime number](../../../primes-primality/prime-number.md)

## Proof depends on

- [The Meissel–Mertens constant](meissel-mertens-constant.md)

## Expansion

Add pages for Vanlalngaia's explicit form of Mertens' third theorem (Theorem 5,
with $\epsilon=-1$ here) and its reciprocal prime sum estimate (Corollary 20).
Record the explicit estimates for Chebyshev's $\vartheta(x)=\sum_{p\le x}\log p$
used in §4: the bound on $|\vartheta(x)-x|$ in the proof of Corollary 19 and
the bound on $\psi(x)-\vartheta(x)$ in (5). Here $\psi(x)=\sum_{p^m\le x}\log p$,
with $p$ prime and $m$ a positive integer.

## Sources

- A. W. Dudek and D. R. Johnston, [*Almost primes between all squares*][dudek2025almost],
  arXiv:2501.18048v3 (2025), Lemma A.1, (A.2) and its proof, p. 14.
  The arXiv listing (Comments, read 2026-12-21) reports acceptance by the *Journal of Number Theory*.
- R. Vanlalngaia, [*Explicit Mertens Sums*][vanlalngaia2017explicit],
  *Integers* 17 (2017), A11, Theorem 5, p. 3 and proof, p. 12; (5), p. 5;
  §4, Corollary 19, Table 1, (24) and Corollary 20, pp. 14–15.

[dudek2025almost]: https://arxiv.org/abs/2501.18048v3
[vanlalngaia2017explicit]: https://math.colgate.edu/~integers/r11/r11.pdf
