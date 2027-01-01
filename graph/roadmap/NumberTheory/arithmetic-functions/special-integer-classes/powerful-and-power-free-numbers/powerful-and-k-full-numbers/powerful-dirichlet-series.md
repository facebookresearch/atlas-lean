# Dirichlet series of the powerful numbers

Let $\zeta$ be the Riemann zeta function. For every complex number $s$ with $\operatorname{Re} s > 1/2$, the
Dirichlet series over the [$2$-full](is-kfull.md) (powerful) positive integers converges, and

$$\sum_{\substack{n \ge 1 \\ n \text{ is } 2\text{-full}}} n^{-s} = \frac{\zeta(2s)\,\zeta(3s)}{\zeta(6s)}.$$

Here $n \ge 1$ is $2$-full when $p^2$ divides $n$ for every prime $p$ dividing $n$, so the term $n = 1$ is included.
Since $\operatorname{Re}(6s) > 3$, the denominator $\zeta(6s)$ is nonzero.

## Depends on

- [$k$-full numbers](is-kfull.md), with $k = 2$

## Proof depends on

- [The indicator of powerful numbers as a Möbius sum](powerful-indicator-as-mobius-sum.md), for the coefficients of the series as a Dirichlet convolution

The rest of its proof multiplies absolutely convergent Dirichlet series, using $\sum_{n \ge 1} n^{-w} = \zeta(w)$ and
$\sum_{n \ge 1} \mu(n)\, n^{-w} = 1/\zeta(w)$ for $\operatorname{Re} w > 1$, where $\mu$ is the Möbius function.

## Sources

- Hugh L. Montgomery and Robert C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, Cambridge Studies in
  Advanced Mathematics 97, Cambridge University Press, 2007, §2.3.1, Exercise 6(a), p. 63, which states this identity
  for real part greater than $1/2$ as an exercise, without proof; originally Bateman and Grosswald (1958), as cited
  there. Author-hosted chapter PDF:
  <https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/06.0_pp_35_75_The_elementary_theory_of_arithmetic_functions.pdf>.
