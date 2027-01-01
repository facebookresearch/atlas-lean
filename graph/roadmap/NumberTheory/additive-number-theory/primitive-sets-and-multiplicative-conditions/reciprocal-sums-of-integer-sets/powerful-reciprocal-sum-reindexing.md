# Reindexing the powerful-number reciprocal series

Let $\mathcal P$ be the set of positive integers $n$ such that $p^2\mid n$ for every prime $p$ dividing $n$. Let $\mathcal Q$ be the set of positive integers $b$ such that $p^2\nmid b$ for every prime $p$. All sums below are finite in value, and

$$
\sum_{n\in\mathcal P}\frac{1}{n}
=\sum_{a=1}^{\infty}\sum_{b\in\mathcal Q}\frac{1}{a^2b^3}
=\left(\sum_{a=1}^{\infty}\frac{1}{a^2}\right)
 \left(\sum_{b\in\mathcal Q}\frac{1}{b^3}\right),
$$

where $a$ ranges over the positive integers. The term $n=1$ corresponds to the pair $(a,b)=(1,1)$.

## Depends on

- [$k$-full numbers](../../../arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers/powerful-and-k-full-numbers/is-kfull.md), with $k=2$.

## Proof depends on

- [Unique square–cube factorization of powerful numbers](powerful-square-cube-factorization.md) gives the bijection for the first equality.
- Reindexing and iterating nonnegative sums preserves the sum. On finite rectangles the terms separate into a product of two partial sums; increasing the cutoffs exhausts all pairs. The square and cube reciprocal series converge, and the squarefree cube series is bounded by the unrestricted cube series.

## Sources

- Hugh L. Montgomery and Robert C. Vaughan, *Multiplicative Number Theory I: Classical Theory* (Cambridge University Press, online 2010), §2.4, p. 67, proof of Theorem 2.16, for the unique representation. The displayed reindexing follows from that representation and gives the separated series for §2.3.1, Exercise 6(a), p. 63, at $s=1$. [Author-hosted chapter PDF](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/06.0_pp_35_75_The_elementary_theory_of_arithmetic_functions.pdf).
