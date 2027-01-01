# Dyadic second moment of the GPY sieve weight

Fix integers $k\ge1$ and $0\le\ell\le k$ and a real $0<\varepsilon<1/2$. Let $N$ tend to infinity through the positive integers, and let the real cutoff $R=R(N)>1$ tend to infinity with $R\le N^{1/2-\varepsilon}$. For an integer $1\le h\le R$, let $\mathcal H\subseteq\{1,\ldots,h\}$ have exactly $k$ elements. Here we use the one-dimensional GPY divisor sum also for $k=1$ and for inadmissible shift sets:

$$
\Lambda_R(n;\mathcal H,\ell)=\frac{1}{(k+\ell)!}\sum_{\substack{1\le d\le R\\ d\mid\prod_{a\in\mathcal H}(n+a)}}\mu(d)\left(\log\frac{R}{d}\right)^{k+\ell},
$$

where $\mu$ is the Möbius function. Enumerating the $k$ distinct shifts gives the Hardy–Littlewood singular series $\mathfrak S(\mathcal H)$: its factor at $p$ is $(1-1/p)^{-k}(1-\nu_p/p)$, where $\nu_p$ counts the residue classes of the shifts. For all sufficiently large $p$, $\nu_p=k$ and the factor is $1+O_k(p^{-2})$. Then

$$
\sum_{N<n\le 2N}\Lambda_R(n;\mathcal H,\ell)^2
=\frac{\binom{2\ell}{\ell}}{(k+2\ell)!}\,N(\log R)^{k+2\ell}\bigl(\mathfrak S(\mathcal H)+o(1)\bigr),
$$

where the sum runs over integers $n$, $\log$ is the natural logarithm, and $o(1)$ tends to zero uniformly in $h$ and $\mathcal H$ in the stated range. In particular, for a fixed shift set with positive singular series, the sum is asymptotic to the displayed main term.

## Depends on

- [Goldston–Pintz–Yıldırım one-dimensional Selberg sieve weights](gpy-one-dimensional-sieve-weights.md)
- [Singular series of a finite shift set](../../prime-patterns/hardy-littlewood-prime-tuples-conjecture/hardy-littlewood-singular-series.md)

## Proof depends on

- [Squarefree generalized divisor sum bound](gpy-squarefree-divisor-sum-bound.md)
- [Leading term of the GPY double contour integral](gpy-double-contour-leading-term.md)

## Sources

- D. A. Goldston, J. Pintz, and C. Y. Yıldırım, "Primes in tuples I", Ann. of Math. (2) 170 (2009), 819–862, doi:10.4007/annals.2009.170.819, Proposition 1, (2.14), p. 827; Section 3, (3.1) and the dyadic subtraction in (3.3), p. 828; proof in Sections 7–8, pp. 840–851.
