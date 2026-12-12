# Asymptotic code bound from a feasible interlacing, as a statement

This is the statement that, for a fixed level $r$, a fixed $0<s<1$ and fixed interlacing arrays $a=(a_1,\dots,a_{r+1})$ and $b=(b_1,\dots,b_r)$ of nonnegative reals with $a_\ell>b_\ell>a_{\ell+1}$ for $1\le\ell\le r$,

$$2\Gamma_r(a,b)>s\quad\Longrightarrow\quad A(n,s)\le 2^{(\Phi_r(a,b)+o(1))n},$$

where $A(n,s)$ is the largest size of a spherical code in $S^{n-1}$ with maximum inner product at most $s$ and the $o(1)$ tends to zero as $n\to\infty$ with $r$, $s$, $a$ and $b$ fixed. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as Theorem 1.2. The source is a preprint; no published version is listed.

## Depends on

- [Admissible spherical codes](is-spherical-code.md)
- [Spherical code maximum and rate](spherical-code-maximum-and-rate.md)
- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md), for $\Gamma_r$ and $\Phi_r$.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): §1, Theorem 1.2 with the definitions of $R_\ell$, $\Gamma_r$ and $\Phi_r$ that precede it, p. 31.
