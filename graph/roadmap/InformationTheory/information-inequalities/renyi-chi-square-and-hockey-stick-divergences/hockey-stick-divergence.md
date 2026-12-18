# Hockey-stick divergence

Let $p, q$ be discrete probability distributions on a set $X$ (each has countable support) and $c \in [0, \infty)$. The *hockey-stick divergence* at factor $c$ is

$$
E_c(p \,\|\, q) = \sum_{x \in X} \big(p(x) - c\, q(x)\big)_+ ,
$$

where $(t)_+ = \max(t, 0)$. An atom with $q(x) = 0$ contributes $p(x)$, and $E_0(p \,\|\, q) = 1$.

## Remarks

The source's claims beyond the statement above. For these distributions [$E_c(p \,\|\, q) \in [0, 1]$](hockey-stick-mem-icc.md), [$E_c$ is antitone in $c$](hockey-stick-antitone.md), [$E_c(p \,\|\, q) = 0$ exactly when $p(x) \le c\, q(x)$ for every $x$](hockey-stick-eq-zero-iff.md), and [$E_1(p \,\|\, q)$ is the total variation distance](hockey-stick-one.md) $\sup_S |p(S) - q(S)|$ on a measurable space with measurable singletons.

## Sources

- C. Dwork and A. Roth, "The Algorithmic Foundations of Differential Privacy", Foundations and Trends in Theoretical Computer Science 9, 2014.
- P. Kairouz, S. Oh and P. Viswanath, "The Composition Theorem for Differential Privacy", IEEE Transactions on Information Theory 63(6), 2017.
