# Reciprocal sum of powerful numbers

Let $\mathcal P$ be the set of positive integers $n$ such that $p^2\mid n$
for every prime divisor $p$ of $n$. Then

$$
\sum_{n\in\mathcal P}\frac1n
=\frac{\zeta(2)\zeta(3)}{\zeta(6)}
=\prod_{p\text{ prime}}\left(1+\frac1{p(p-1)}\right).
$$

The series and product converge. Each powerful integer is counted once,
and $1\in\mathcal P$ is included. Thus the reciprocal sum over powerful
integers greater than $1$ is the displayed constant minus $1$.

## Depends on

- [$k$-full numbers](../../arithmetic-functions/special-integer-classes/powerful-and-k-full-numbers/is-kfull.md), with $k=2$.

## Proof depends on

- [Dirichlet series of the powerful numbers](../../arithmetic-functions/special-integer-classes/powerful-and-k-full-numbers/powerful-dirichlet-series.md), at $s = 1$, for the zeta quotient

The product form follows from the Euler products of $\zeta(2)$, $\zeta(3)$ and $\zeta(6)$, whose factor at $p$ the
Sources compute.

## Remarks

Give the unique representation $n=a^2b^3$ with $a\ge1$ and squarefree
$b\ge1$. Establish the nonnegative double-sum reindexing and the squarefree
Dirichlet series $\sum_{b\text{ squarefree}}b^{-3}=\zeta(3)/\zeta(6)$.

## Sources

- Hugh L. Montgomery and Robert C. Vaughan, *Multiplicative Number Theory I:
  Classical Theory*, §2.3.1, Exercise 6(a), p. 63 (credited there to Bateman
  and Grosswald). The exercise states
  $\sum_{n\in\mathcal P}n^{-s}=\zeta(2s)\zeta(3s)/\zeta(6s)$ for
  $\operatorname{Re}s>1/2$. Taking $s=1$ gives the zeta quotient above;
  the Euler factor is $1+p^{-2}/(1-p^{-1})=1+1/(p(p-1))$.
  Author-hosted chapter PDF:
  <https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/06.0_pp_35_75_The_elementary_theory_of_arithmetic_functions.pdf>.
- Solomon W. Golomb, *Powerful Numbers*, American Mathematical Monthly 77
  (1970), 848–852, <https://doi.org/10.1080/00029890.1970.11992598>
  (historical reference).
