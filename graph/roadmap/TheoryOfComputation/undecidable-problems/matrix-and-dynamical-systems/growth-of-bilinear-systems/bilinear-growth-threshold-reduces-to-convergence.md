# The bilinear growth threshold reduces to convergence

Let $d\ge1$ be an integer and let $S=(\ast,s)$ be a bilinear system on $\mathbb{R}^d$ whose standard-basis coefficients and seed entries are nonnegative rationals. With $0_d$ the zero vector in $\mathbb{R}^d$, define $F(S)=(\star,(0_d,1,1))$ on $\mathbb{R}^{d+2}=\mathbb{R}^d\times\mathbb{R}\times\mathbb{R}$ by

$$
(x,a,u)\star(y,b,v)=(x\ast y+ab\,s,0,uv)
$$

for all $x,y\in\mathbb{R}^d$ and $a,b,u,v\in\mathbb{R}$. The output has nonnegative rational coefficients and seed entries, and its finite rational data are computable from those of $S$.

For $U\in\{S,F(S)\}$ and every integer $n\ge1$, let $g_U(n)$ be the largest coordinate over the evaluations of all binary bracketings of $n$ copies of the seed of $U$. Set $\lambda_S=\limsup_{n\to\infty}g_S(n)^{1/n}$. The sequence $(g_{F(S)}(n)^{1/n})_{n\ge1}$ converges to a real limit if and only if $\lambda_S\le1$. When it converges, its limit is $1$.

## Depends on

- [Bilinear systems, their combinations, and their growth rate](bilinear-systems-growth-rate.md)
- [Rational Data](rational-data.md)

## Proof depends on

- [Leaf doubling for nonnegative bilinear systems](leaf-doubling-for-nonnegative-bilinear-systems.md)

## Sources

- Vuong Bui, "Growth of bilinear maps III: Decidability", [arXiv:2201.09850v3](https://arxiv.org/abs/2201.09850v3), Section 4, Proposition 1 and the construction and convergence criterion in the proof of Theorem 3.
