# Large deviation rates of a constrained random walk

Let $\pi$ be the [stationary distribution](stationary-distribution-under-a-linear-lyapunov-function.md) of a constrained homogeneous random walk in $\mathbb Z_+^d$, $d \ge 1$, with a linear Lyapunov function. For $v \in \mathbb R^d$ with nonnegative entries write $\lfloor v n \rfloor$ for the vector of the integer parts $\lfloor v_i n \rfloor$. The *lower* and the *upper large deviation rate* of $\pi$ in the direction $v$ are

$$
L_-(v) = -\limsup_{n \to \infty} \frac{\log \pi(\lfloor v n \rfloor)}{n}, \qquad
L_+(v) = -\liminf_{n \to \infty} \frac{\log \pi(\lfloor v n \rfloor)}{n},
$$

with $\log 0 = -\infty$. They lie in $[0, \infty]$ and $L_-(v) \le L_+(v)$. If the two rates are equal and finite with common value $L$, then $\pi(\lfloor v n \rfloor) = e^{-L n + o(n)}$ as $n \to \infty$. If $\pi(\lfloor v n \rfloor) = 0$ for all large $n$, both rates are $+\infty$.

## Depends on

- [Stationary distribution of a constrained random walk with a linear Lyapunov function](stationary-distribution-under-a-linear-lyapunov-function.md)

## Expansion

A good expansion first compares the definition with formulas (6) and (7) in Section 3 of Gamarnik's paper, in particular the sign in front of the limits.

## Sources

- D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 3, formulas (6) and (7), in the numbering of arXiv:math/0204268v1 (not read; unverified).
