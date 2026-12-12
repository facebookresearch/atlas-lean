# The square domino problem is undecidable above every fixed multiplicative baseline

For every fixed real number $\varepsilon>0$, there is no algorithm which, given a positive integer $n$ and a set

$$
P\subseteq\{0,1\}^{D_{n,n}},\qquad |P|\le(1+\varepsilon)n^2,
$$

decides whether $V(P)$ is empty. The parameter $\varepsilon$ is fixed outside the input, and the bound is non-strict.

For an arbitrary real $\varepsilon>0$, including a non-computable one, choose a rational number $\varepsilon'$ with $0<\varepsilon'\le\varepsilon$ and apply the square-threshold result to the computable unbounded function $f(n)=\lfloor\varepsilon'n\rfloor$. Its binary instances satisfy

$$
n^2+f(n)n\le(1+\varepsilon')n^2\le(1+\varepsilon)n^2.
$$

## Depends on

- [Subshifts from allowed rectangular patterns](allowed-rectangular-pattern-subshifts.md)

## Proof depends on

- [The square domino problem with unbounded linear excess is undecidable](square-domino-problem-with-unbounded-linear-excess-is-undecidable.md)

## Sources

- J. Kari and E. Moutot, "Decidability and periodicity of low complexity tilings", *Theory of Computing Systems* 67(1):125–148, 2023 (online 2021), doi:10.1007/s00224-021-10063-8; read in arXiv:1904.01267v2: Corollary 11 and its proof in Section 3 for the binary square-threshold result, and the “In particular” consequence immediately after it for every real $\varepsilon>0$.
