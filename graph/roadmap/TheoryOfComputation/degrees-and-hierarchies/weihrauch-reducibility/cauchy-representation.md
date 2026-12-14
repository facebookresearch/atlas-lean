# Cauchy representation

Let $(X,d,\alpha)$ be a computable metric space. Its Cauchy representation sends a
sequence $p\in\mathbb N^{\mathbb N}$ to

$$
\delta_X(p)=\lim_{n\to\infty}\alpha(p(n)).
$$

The domain consists of the $p$ for which $(\alpha(p(n)))_n$ converges in $X$ and
$d(\alpha(p(i)),\alpha(p(j)))<2^{-j}$ for every $i>j$. This definition needs only
the metric and the dense sequence; the limit is taken in the given space.

The distance condition makes the sequence Cauchy, so convergence in $X$ is automatic when $X$ is
complete, as with $\mathbb N$ with its usual discrete metric, $\mathbb R$ and $[0,1]$.
On $\mathbb Q$, a sequence of rationals with $|\alpha(p(n))-\sqrt 2|<2^{-n-1}$ satisfies
the distance condition but has no limit in $\mathbb Q$. A standard enumeration of
the rationals for $\mathbb R$, and of the rationals in $[0,1]$ for the interval,
gives the usual representations of those spaces.

## Depends on

- [Computable metric space](computable-metric-space.md)
- [Representation of a set](representation-of-a-set.md)

## Sources

- [V. Brattka, G. Gherardi and A. Pauly, *Weihrauch Complexity in Computable Analysis*, arXiv:1707.03202v4, 7 December 2018](https://arxiv.org/abs/1707.03202v4): Definition 2.6, item 2 (p. 6); Proposition 7.7, item 1 (p. 23). Published in V. Brattka and P. Hertling (eds.), *Handbook of Computability and Complexity in Analysis*, Springer, 2021, pp. 367–417, [doi:10.1007/978-3-030-59234-9_11](https://doi.org/10.1007/978-3-030-59234-9_11). Locators refer to arXiv v4. The convergence requirement supplements the stated distance condition to make the decoder well defined on incomplete spaces. It is redundant on complete spaces.
