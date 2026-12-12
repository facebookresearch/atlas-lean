# The Kesten–Stigum theorem

Start a Galton–Watson tree from one root with offspring law $L$ on
$\mathbb N$, mean $1<m<\infty$, and
[extinction probability](extinction-prob.md) $q<1$.
Let $Z_n$ be the size of generation $n$, and let $W$ be the almost-sure [limit of $Z_n/m^n$](galton-watson-martingale/normalized-galton-watson-martingale.md)
under its ordinary law $P$, and write $\mathbb P$ and $\mathbb E$ for probability and expectation under $P$;
in condition 3, $L$ also denotes a random variable with law $L$. With $0\log^+0=0$, the following are equivalent:

1. $\mathbb P(W=0)=q$;
2. $\mathbb EW=1$;
3. $\mathbb E[L\log^+L]<\infty$.

If these fail, $W=0$ almost surely, including on survival. Thus a finite
supercritical mean alone does not guarantee positive normalized growth
on survival.

## Depends on

- [The Galton–Watson martingale and limit](galton-watson-martingale/normalized-galton-watson-martingale.md)
- [Extinction probability](extinction-prob.md)

## Proof depends on

- [The size-biased tree](size-biased-galton-watson-measure-and-spine-deco.md)
- [Martingale-density decomposition](dichotomy-lemma-for-a-nonnegative-martingale-den.md)
- [Size-biased tree growth](spine-growth-lemma-log-moment-controls-w-n-under.md)
- [Extinction criterion](extinction-prob-eq-one-iff.md)

## Sources

- R. Lyons and Y. Peres, *Probability on Trees and Networks*, corrected edition of August 19, 2026, <https://rdlyons.pages.iu.edu/prbtree/book.pdf>, Section 5.1, Kesten–Stigum statement and Corollary 5.7; Section 12.2, equations (12.5)–(12.7) and proof.
- R. Lyons, R. Pemantle and Y. Peres, "Conceptual proofs of L log L criteria for mean behavior of branching processes", Annals of Probability 23 (1995), 1125–1138, <https://doi.org/10.1214/aop/1176988176> (historical reference; the proof followed here is the textbook argument).
- H. Kesten and B. P. Stigum, "A limit theorem for multidimensional Galton–Watson processes", Annals of Mathematical Statistics 37 (1966), 1211–1223, <https://doi.org/10.1214/aoms/1177699266> (original reference).
