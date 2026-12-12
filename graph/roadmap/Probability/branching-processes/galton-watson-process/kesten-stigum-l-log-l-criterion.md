# The Kesten–Stigum theorem

Let $L$ be a random variable with values in $\mathbb N=\{0,1,2,\ldots\}$,
and consider the Galton–Watson process started from one individual in which
each individual independently has a number of children with the law of $L$.
Assume that its [mean offspring number](mean.md) $m=\mathbb EL$ satisfies
$1<m<\infty$; nothing else is assumed about the law of $L$, so for instance
$\mathbb P(L=0)=0$ is allowed. Let $q$ be the
[extinction probability](extinction-prob.md), let $Z_n$ be the size of
generation $n$, and let $W$ be the almost-sure limit of the
[normalized martingale](galton-watson-martingale/normalized-galton-watson-martingale.md)
$Z_n/m^n$. Write $\log^+x=\max(\log x,0)$ for $x>0$, with $0\log^+0=0$, so
that $\mathbb E[L\log^+L]\in[0,\infty]$. Then the following are equivalent:

1. $\mathbb P(W=0)=q$;
2. $\mathbb EW=1$;
3. $\mathbb E[L\log^+L]<\infty$.

If $\mathbb E[L\log^+L]=\infty$, then $W=0$ almost surely.

## Depends on

- [Mean offspring number](mean.md)
- [Extinction probability](extinction-prob.md)
- [The Galton–Watson martingale and limit](galton-watson-martingale/normalized-galton-watson-martingale.md)

## Proof depends on

- [The Galton–Watson martingale and limit](galton-watson-martingale/normalized-galton-watson-martingale.md)
- [The size-biased tree](size-biased-galton-watson-measure-and-spine-deco.md)
- [Martingale-density decomposition](dichotomy-lemma-for-a-nonnegative-martingale-den.md)
- [Size-biased tree growth](spine-growth-lemma-log-moment-controls-w-n-under.md)
- [Extinction criterion](extinction-prob-eq-one-iff.md)

## Remarks

The source's claims beyond the statement above. Lyons and Peres, Section 1.6,
p. 9, with $p_k$ the probability of $k$ children: "When $1 < m < \infty$, the
following are equivalent: (i) $W > 0$ a.s. on the event of nonextinction;
(ii) $\sum_{k=1}^{\infty} p_k k \log k < \infty$." Section 5.1, p. 137,
right after the theorem, where (iii) is condition 3 above: "Since (iii)
requires barely more than the existence of a mean, generation sizes
“typically” do grow as expected. When (iii) fails, however, the means $m^n$
overestimate the rate of growth."

## Sources

- R. Lyons and Y. Peres, *Probability on Trees and Networks*, corrected edition of August 19, 2026, <https://rdlyons.pages.iu.edu/prbtree/book.pdf>, Section 1.6 (p. 9); Section 5.1, Corollary 5.7 and the Kesten–Stigum theorem (p. 137); Section 12.2, equations (12.5)–(12.7) and the proof of the Kesten–Stigum theorem (pp. 417–418).
- R. Lyons, R. Pemantle and Y. Peres, "Conceptual proofs of L log L criteria for mean behavior of branching processes", Annals of Probability 23 (1995), 1125–1138, <https://doi.org/10.1214/aop/1176988176> (historical reference; the proof followed here is the textbook argument).
- H. Kesten and B. P. Stigum, "A limit theorem for multidimensional Galton–Watson processes", Annals of Mathematical Statistics 37 (1966), 1211–1223, <https://doi.org/10.1214/aoms/1177699266> (original reference).
