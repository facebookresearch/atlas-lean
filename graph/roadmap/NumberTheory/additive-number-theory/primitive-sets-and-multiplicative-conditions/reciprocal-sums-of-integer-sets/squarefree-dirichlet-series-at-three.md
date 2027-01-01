# The squarefree Dirichlet series at 3

Let $\mathcal Q$ be the set of positive integers $b$ such that $p^2\nmid b$ for every prime $p$. For real $t>1$, write $\zeta(t)=\sum_{m=1}^{\infty}m^{-t}$, where $m$ ranges over the positive integers. The following series and prime product both converge:

$$
\sum_{b\in\mathcal Q}\frac{1}{b^3}
=\prod_{p\text{ prime}}(1+p^{-3})
=\frac{\zeta(3)}{\zeta(6)}.
$$

The sum includes $b=1$. The product is the limit over primes $p\le x$ as the real cutoff $x$ tends to infinity.

## Proof depends on

- Unique prime factorization: expanding a finite product adds one term for each subset of its primes, including the empty subset for $b=1$.
- Monotone convergence of nonnegative sums: the finite expansions exhaust $\mathcal Q$ and are bounded by $\zeta(3)$.
- The Euler products for $\zeta(3)$ and $\zeta(6)$, using $1+p^{-3}=(1-p^{-6})/(1-p^{-3})$ at each prime. The denominator of the limiting zeta quotient is positive.

## Sources

- Hugh L. Montgomery and Robert C. Vaughan, *Multiplicative Number Theory I: Classical Theory* (Cambridge University Press, online 2010), §2.1, p. 37, the squarefree Dirichlet-series identity immediately following the proof of Theorem 2.2, specialized to $s=3$. [Author-hosted chapter PDF](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/06.0_pp_35_75_The_elementary_theory_of_arithmetic_functions.pdf).
