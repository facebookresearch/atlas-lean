# Comparing roots after doubling the leaf count

Let $g(m)$ be the largest coordinate among all bracketings of $m\ge 1$ copies of the seed of a bilinear system on $\mathbb R^d$, $d\ge 1$, whose coefficients and seed entries are nonnegative. Write $\lambda=\limsup_{m\to\infty}g(m)^{1/m}$. The sequence of maxima in the last step of Bui's reduction has $h(1)=1$ and, for every $m\ge 1$,

$$
h(2m+1)=1,\qquad h(2m)=\max\{1,g(m)\}.
$$

The remaining proof obligation is to justify the threshold comparison: when does $h(n)^{1/n}$ converge, in terms of whether $\lambda\le 1$? An expansion should give a sourced or checked argument for the even subsequence with root index $2m$, including the boundary $\lambda=1$, without assuming that $g(m)^{1/m}$ itself converges.

## Depends on

- [Bilinear systems and their growth rate](bilinear-systems-and-their-growth-rate.md)

## Proof depends on

- [The roots of the largest entries are bounded above](../../bilinear-systems-and-their-growth-rate/exists-root-entry-bound.md)

## Sources

- Vuong Bui, “Growth of bilinear maps III: Decidability,” *Theoretical Computer Science* 1056 (2025), 115515, [doi:10.1016/j.tcs.2025.115515](https://doi.org/10.1016/j.tcs.2025.115515); [arXiv:2201.09850v3](https://arxiv.org/abs/2201.09850v3), §4, proof of Theorem 3, the odd and even maxima and the final threshold comparison.
