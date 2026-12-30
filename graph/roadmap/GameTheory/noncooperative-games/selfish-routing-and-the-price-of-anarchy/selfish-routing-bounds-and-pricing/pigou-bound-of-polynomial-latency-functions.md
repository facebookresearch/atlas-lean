# Pigou bound of polynomial latency functions

For an integer $d\ge 1$, let $\mathcal C_d$ be the class of polynomials of degree at most $d$ with nonnegative real coefficients, viewed as latency functions on $[0,\infty)$. Thus $c\in\mathcal C_d$ means that $c(x)=\sum_{i=0}^{d}a_i x^i$ for all $x\ge 0$, with $a_i\ge 0$ for every $i$.

The [Pigou bound](pigou-bound-of-a-class-of-latency-functions.md) of this class is

$$
\alpha(\mathcal C_d) = \Bigl(1 - d\,(d+1)^{-(d+1)/d}\Bigr)^{-1}.
$$

## Sources

- Tim Roughgarden, "The Price of Anarchy is Independent of the Network Topology", Journal of Computer and System Sciences, 2003.
- Tim Roughgarden, "CS364A: Algorithmic Game Theory, Lecture Notes", Stanford University, Fall 2013, 2013.
