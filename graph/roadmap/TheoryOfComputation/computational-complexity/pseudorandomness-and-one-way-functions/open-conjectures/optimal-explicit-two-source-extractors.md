# Optimal Explicit Two-Source Extractors

Is there an explicit two-source extractor for independent $n$-bit sources of min-entropy $k = O(\log n)$ whose error is $2^{-\Omega(k)}$ and whose output has $\Omega(k)$ bits? Explicit constructions now reach min-entropy $O(\log n)$, but only with constant error and a single output bit.

For a random variable $X$ on $\{0,1\}^n$ write $H_\infty(X) = -\log_2 \max_{x} \Pr[X = x]$ for its min-entropy, $U_m$ for the uniform distribution on $\{0,1\}^m$ and $\Delta$ for statistical distance. A function $\mathrm{Ext} : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}^m$ is a $(k, \varepsilon)$ two-source extractor when

$$\Delta\bigl(\mathrm{Ext}(X, Y), U_m\bigr) \le \varepsilon$$

holds for every pair of independent random variables $X$ and $Y$ on $\{0,1\}^n$ with $H_\infty(X) \ge k$ and $H_\infty(Y) \ge k$.

**Question.** Are there constants $C, c > 0$ and functions $\mathrm{Ext}_{n,k} : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}^{m(n,k)}$, one for every $n \ge 2$ and every integer $k$ with $C \log_2 n \le k \le n$, such that $m(n,k) \ge ck$, each $\mathrm{Ext}_{n,k}$ is a $(k, 2^{-ck})$ two-source extractor, and $\mathrm{Ext}_{n,k}(x, y)$ is computable from $(n, k, x, y)$ in time polynomial in $n$?

Both sources have the same length $n$ and the same entropy bound $k$. At the lowest entropy $k = \lceil C \log_2 n \rceil$ the required error $2^{-ck}$ is at most $n^{-cC}$, so the endpoint case asks for polynomially small error and $\Omega(\log n)$ output bits.

## Depends on

- [Guessing probability, min-entropy and collision probability](../../../../ComputerScience/cryptography/randomness-extraction/guessing-probability-min-entropy-and-collision.md)

## Proof depends on

- [Li: two-source extractors for asymptotically optimal min-entropy and log-Ramsey graphs](../non-malleable-extraction-and-explicit-ramsey-graphs/two-source-extractors-for-logarithmic-min-entropy.md)
- [Ben-Aroya-Doron-Ta-Shma: an efficient reduction from two-source to non-malleable extractors](../non-malleable-extraction-and-explicit-ramsey-graphs/two-source-extraction-at-near-logarithmic-entropy.md)
- [Chattopadhyay-Zuckerman: explicit two-source extractors for polylogarithmic min-entropy](../non-malleable-extraction-and-explicit-ramsey-graphs/explicit-two-source-extractors-for-polylogarithmic-entropy.md)

## What would settle it

A positive answer is an explicit family meeting all three requirements at once: min-entropy $C \log_2 n$, error $2^{-ck}$ and output length $ck$, uniformly in $k$. A construction that achieves only constant error, or only $O(1)$ output bits, at logarithmic min-entropy does not settle it. A negative answer requires showing that no family computable in polynomial time meets these parameters for any choice of the constants $C$ and $c$.

## Status

As of 2026-12-12, the cited sources pose explicit two-source extraction at these parameters as open in the versions cited; this page does not certify its present status. Chattopadhyay and Zuckerman give explicit one-bit two-source extractors for min-entropy $\log^{C} n$ with error $n^{-\Omega(1)}$. Li reaches min-entropy $O(\log n)$ through asymptotically optimal seeded non-malleable extractors, with constant error.

## Sources

- E. Chattopadhyay and D. Zuckerman, "Explicit two-source extractors and resilient functions", *Annals of Mathematics* 189(3), 2019; STOC 2016; [ECCC report TR15-119](https://eccc.weizmann.ac.il/report/2015/119/).
- X. Li, "Two source extractors for asymptotically optimal entropy, and (many) more", FOCS 2023, arXiv:2303.06802v2.
