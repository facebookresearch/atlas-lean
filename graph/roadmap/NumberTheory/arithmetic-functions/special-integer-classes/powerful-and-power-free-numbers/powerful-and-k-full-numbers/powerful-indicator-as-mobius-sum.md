# The indicator of powerful numbers as a Möbius sum

Let $\mu$ be the [Möbius function](../../../multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md).
For every integer $n \ge 1$,

$$\sum_{\substack{a, b, c \ge 1 \\ a^2 b^3 c^6 = n}} \mu(c) = \begin{cases} 1 & \text{if } n \text{ is } 2\text{-full}, \\ 0 & \text{otherwise}, \end{cases}$$

where the sum runs over the triples $(a, b, c)$ of positive integers with $a^2 b^3 c^6 = n$, and $n$ is
[$2$-full](is-kfull.md) (powerful) when $p^2$ divides $n$ for every prime $p$ dividing $n$. In particular $n = 1$ is
$2$-full, and the sum is $1$ there.

## Depends on

- [$k$-full numbers](is-kfull.md), with $k = 2$
- [Möbius function](../../../multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md), for $\mu$

## Proof depends on

This node has no prerequisites.

## Sources

- Hugh L. Montgomery and Robert C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, Cambridge Studies in
  Advanced Mathematics 97, Cambridge University Press, 2007, §2.3.1, Exercise 6(b), p. 63, which states this identity
  as an exercise, without proof; originally Bateman and Grosswald (1958), as cited there. Author-hosted chapter PDF:
  <https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/06.0_pp_35_75_The_elementary_theory_of_arithmetic_functions.pdf>.
