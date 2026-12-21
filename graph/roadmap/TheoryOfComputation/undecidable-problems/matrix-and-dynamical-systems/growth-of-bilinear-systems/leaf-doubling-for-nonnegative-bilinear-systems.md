# Leaf doubling for nonnegative bilinear systems

Let $d\ge1$ be an integer and let $S=(\ast,s)$ be a bilinear system on $\mathbb{R}^d$ whose standard-basis coefficients and seed entries are nonnegative. Write $0_d$ for the zero vector in $\mathbb{R}^d$. Define $D=(\diamond,(0_d,1))$ on $\mathbb{R}^{d+1}=\mathbb{R}^d\times\mathbb{R}$ by

$$
(x,a)\diamond(y,b)=(x\ast y+ab\,s,0)
$$

for all $x,y\in\mathbb{R}^d$ and $a,b\in\mathbb{R}$. This system has nonnegative coefficients and seed entries; they are rational whenever those of $S$ are rational.

For $U\in\{S,D\}$ and each integer $n\ge1$, let $g_U(n)$ be the largest coordinate over the evaluations of all binary bracketings of $n$ copies of the seed of $U$. Then $g_D(1)=1$ and, for every integer $m\ge1$,

$$
g_D(2m)=g_S(m),\qquad g_D(2m+1)=0.
$$

## Depends on

- [Bilinear systems, their combinations, and their growth rate](bilinear-systems-growth-rate.md)

## Proof depends on

- [Combinations](combinations.md)

## Sources

- Vuong Bui, "Growth of bilinear maps III: Decidability", [arXiv:2201.09850v3](https://arxiv.org/abs/2201.09850v3), Section 4, Proposition 1, including equation (6) and the one-leaf case in its proof.
