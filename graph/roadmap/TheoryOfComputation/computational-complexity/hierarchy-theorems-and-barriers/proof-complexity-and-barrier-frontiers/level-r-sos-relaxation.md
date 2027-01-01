# Level-r Sum-of-Squares relaxation

Let $n,m,d,r$ be nonnegative integers, with $r\ge 2d$, and let $P_0,\ldots,P_m$ be real polynomials in $n$ variables of total degree at most $d$.

For the polynomial optimization program

$$
\max P_0
\quad\text{subject to}\quad
P_i^2=0\qquad (1\le i\le m),
$$

the $r$-round Sum-of-Squares semidefinite relaxation is the maximization problem

$$
\max_{\widetilde{\mathbb E}}
\widetilde{\mathbb E}P_0,
$$

where $\widetilde{\mathbb E}$ ranges over all [level-$r$ pseudo-expectation functionals](level-r-pseudo-expectation-functional.md) satisfying

$$
\widetilde{\mathbb E}(P_i^2)=0
\qquad (1\le i\le m).
$$

Its value is this maximum when the maximum is attained. It need not be: for $n=1$, $P_0=X_1$ and no constraints, evaluation at any real number is admissible, so $\widetilde{\mathbb E}P_0$ takes arbitrarily large values; and if $P_1=1$, no functional is admissible, since $\widetilde{\mathbb E}(1)=1$.

## Depends on

- [Level-r pseudo-expectation functional](level-r-pseudo-expectation-functional.md)

## Proof depends on

None.

## Sources

- B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. Kelner, D. Steurer and Y. Zhou, "Hypercontractivity, sum-of-squares proofs, and their applications", *Proceedings of the 44th Annual ACM Symposium on Theory of Computing (STOC)*, pp. 307–326, 2012, [doi:10.1145/2213977.2214006](https://doi.org/10.1145/2213977.2214006); [arXiv:1205.4484v3](https://arxiv.org/abs/1205.4484v3), Section 3.
