# Non-containment makes the separator net prime

Let $\mathcal A$ and $\mathcal B$ be one-counter nets over the same alphabet. If $L(\mathcal A)\not\subseteq L(\mathcal B)$, then their two-counter separator net $\mathcal C$ is prime and, in particular, dimension-minimal.

## Proof idea

Fix $u\in L(\mathcal A)\setminus L(\mathcal B)$, and let $m$ be the maximum final counter value of an accepting run of $\mathcal A$ on $u$. For a suffix $v$ over the alphabet of the block-partition net $\mathcal P$, the word $u\diamond v$ belongs to $L(\mathcal C)$ exactly when $\mathcal P$ accepts $v$ starting with counters $(m,0)$. Here $\diamond$ is the fresh separator. The proof adapts the pumping argument for primality to words with this fixed prefix and initial credit; it does not assume that $m=0$.

## Depends on

- [The separator construction for two one-counter nets](separator-construction.md)
- [Prime and dimension-minimal counter nets](prime-and-dimension-minimal-counter-nets.md)

## Proof depends on

- [The block-partition net is prime](block-partition-net-is-prime.md) (the zero-start argument being adapted).
- [Pumping the same block in several one-counter nets](synchronizing-block-pumping.md) (the fixed-prefix use of that argument).

## Sources

- S. Almagor, G. Avni, H. Sinclair-Banks and A. Yeshurun, [*Dimension-Minimality and Primality of Counter Nets*](https://doi.org/10.1007/978-3-031-57231-9_11), FoSSaCS 2024, §5, proof of Theorem 2, non-containment case, p. 243; see §§4.3–4.4 for the argument it adapts.
