# Upper bound on the Good–Turing singleton factor

For every integer $N\ge 1$ and every real $p\in[0,1]$,

$$
p(1-p)^{N-1}\le \frac{1}{N}.
$$

For $N=1$ the inequality is $p\le 1$, with equality at $p=1$. The zeroth power is one even when its base is zero.

## Depends on

## Proof depends on

- [Poisson-binomial law with equal probabilities is binomial](../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/poisson-binomial-pmf-const.md)
- [Nonnegativity of the Poisson-binomial mass function](../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/poisson-binomial-pmf-nonneg.md)
- [Poisson-binomial masses sum to one](../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/sum-poisson-binomial-pmf.md)

## Sources

- N. Rajaraman, A. Thangaraj and A. T. Suresh, [*Minimax Risk for Missing Mass Estimation*](https://arxiv.org/pdf/1705.05006v1), arXiv:1705.05006v1 (2017), §II, p. 2. For $N\ge 2$, the pointwise bound $T\in[0,1]$ in the proof of Lemma 1 specializes to $Np(1-p)^{N-1}\le 1$ at $u\ne v$, $i=2$, $j=1$, $n=N-1$, $p(u)=p$ and $p(v)=0$. The proof of Lemma 2 gives the univariate $T$ at $i=2$, $n=N-1$; the lemma itself bounds a sum. Conference edition: IEEE ISIT 2017 (not read; unverified).
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`unitInterval.le_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UnitInterval.lean#L176-L177) for $N=1$ and [`pow_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L407-L408) for the zeroth-power convention.
