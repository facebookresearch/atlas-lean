# Reciprocal sum of powerful numbers

Let $\mathcal P$ be the set of positive integers $n$ such that $p^2\mid n$ for every prime $p$ dividing $n$. For real $t>1$, write $\zeta(t)=\sum_{m=1}^{\infty}m^{-t}$, where $m$ ranges over the positive integers. Then the reciprocal series and the prime product both converge, and

$$
\sum_{n\in\mathcal P}\frac{1}{n}
=\frac{\zeta(2)\zeta(3)}{\zeta(6)}
=\prod_{p\text{ prime}}\left(1+\frac{1}{p(p-1)}\right).
$$

The sum counts each integer once, including $1$. The product is the limit of the finite products over primes $p\le x$ as the real cutoff $x$ tends to infinity. Restricting the sum to $n>1$ subtracts $1$ from the displayed value.

## Depends on

- [$k$-full numbers](../../../arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers/powerful-and-k-full-numbers/is-kfull.md), with $k=2$.

## Proof depends on

- [Dirichlet series of the powerful numbers](../../../arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers/powerful-and-k-full-numbers/powerful-dirichlet-series.md), at $s = 1$, for the zeta quotient
- [Reindexing the powerful-number reciprocal series](powerful-reciprocal-sum-reindexing.md) expresses the sum as $\zeta(2)$ times the squarefree series at $3$.
- [The squarefree Dirichlet series at 3](squarefree-dirichlet-series-at-three.md) evaluates that series and gives its prime product.
- The Euler product for $\zeta(2)$ supplies the factor $(1-p^{-2})^{-1}$. At each prime cutoff, multiply the two finite products and use $(1+p^{-3})/(1-p^{-2})=1+1/(p(p-1))$. Taking the limit gives the stated prime product.

## Sources

- Hugh L. Montgomery and Robert C. Vaughan, *Multiplicative Number Theory I: Classical Theory* (Cambridge University Press, online 2010), §2.3.1, Exercise 6(a), p. 63, credited there to Bateman and Grosswald. The exercise states the Dirichlet-series identity for $\operatorname{Re}s>1/2$; the displayed sum is its specialization at $s=1$. [Author-hosted chapter PDF](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/06.0_pp_35_75_The_elementary_theory_of_arithmetic_functions.pdf).
