# Solymosi–Vu's dimension transfer for distinct distances

Fix integers $d\ge d_0\ge 1$. For an integer $j\ge 1$ and $n\ge 1$, let
$g_j(n)$ be the minimum number of distinct positive Euclidean distances
among the pairs of a set of $n$ distinct points in $\mathbb R^j$. Let
$t_j(n)$ be the minimum, over the same sets $A$, of the largest number
of distinct distances from one point $v\in A$ to points in
$A\setminus\{v\}$. Fix one convention throughout: either $h_j=g_j$ for all
$j$ or $h_j=t_j$ for all $j$.

Suppose $\alpha>0$, $c_0>0$, $n_0\ge 2$ is an integer, and
$h_{d_0}(n)\ge c_0 n^\alpha$ for every integer $n\ge n_0$. Then there are
$c>0$ and an integer $N\ge 2$, depending only on $d,d_0,\alpha,c_0,n_0$, such
that $h_d(n)\ge c n^\beta$ for every integer $n\ge N$, where

$$
\beta=\frac{2d}{(d+d_0+1)(d-d_0)+2d_0/\alpha}.
$$

For $d=d_0$ this is the input bound itself, with $\beta=\alpha$.

## Depends on

- [Minimum number of distinct distances](../../../../part-01/distinct-and-unit-distances/minimal-distinct-distances.md), for $g_j$.
- [Number of distinct distances from a point](../../../../part-01/distinct-and-unit-distances/distinct-distances-from.md), for the quantity maximized and then minimized in $t_j$.

## Proof depends on

- [The one-dimension recurrence for distinct distances](solymosi-vu-distinct-distances-one-step.md).
- [Tardos's planar pinned distinct-distances bound](tardos-planar-pinned-distances.md), for the first step if $d_0=1<d$.

## Expansion

Section 2.1 first derives Corollary 2.3 from Theorem 2.1. Corollary 2.4
iterates the resulting exponent update: with $\alpha_{d_0}=\alpha$,

$$
\alpha_j=\frac{j\alpha_{j-1}}{j\alpha_{j-1}+j-1}\qquad(d_0<j\le d).
$$

In Fact 2.5, setting $\gamma_j=1/\alpha_j$ gives
$j\gamma_j=j+(j-1)\gamma_{j-1}$. Summing this recurrence gives (12), the
closed form above. Theorem 2.1 applies to the steps with $j\ge 3$.

Derived here, not stated by the cited sources: if $d_0=1<d$, the first step
is supplied by the planar bound, not by Theorem 2.1. The hypothesis in
one dimension forces $\alpha\le 1$, since an equally spaced set on the
line determines only $n-1$ positive distances. Thus the recurrence asks
for $\alpha_2=2\alpha/(2\alpha+1)\le 2/3$, which Tardos's pinned bound
supplies for either counting convention. Subsequent steps have $j\ge 3$.

## Sources

- J. Solymosi and V. H. Vu, [*Near optimal bounds for the Erdős distinct distances problem in high dimensions*](https://doi.org/10.1007/s00493-008-2099-1), *Combinatorica* 28 (2008), 113–125, Theorem 1.2(a), (1), p. 114; §2, definition of the pinned minimum and the all-pairs variant, pp. 115–116; §2.1, Corollaries 2.3–2.4 and Fact 2.5, pp. 116–117.
