# Doubling the leaf count of a nonnegative bilinear system

Let $*$ be a bilinear operation on $\mathbb R^d$ with nonnegative coefficients in the standard basis, where $d\ge 1$, and let $s\in\mathbb R^d$ have nonnegative coordinates. For $m\ge 1$, let $g(m)$ be the largest coordinate of any vector obtained by bracketing $m$ copies of $s$ with $*$.

On $\mathbb R^d\times\mathbb R$ take the seed $s'=(0,1)$ and the bilinear operation

$$
(x,i)*'(y,j)=(ij s+x*y,\,0).
$$

If $g'(n)$ is the analogous largest coordinate over all bracketings of $n$ copies of $s'$, then for every $m\ge 1$,

$$
g'(2m)=g(m),\qquad g'(2m+1)=0.
$$

The odd-size assertion starts at three leaves: at one leaf the seed has last coordinate one.

## Proof idea

Two leaves give $s'*'s'=(s,0)$. Above a pair of leaves the last coordinate vanishes, so the term $ij s$ can occur only when both inputs are leaves. A tree with nonzero first block must therefore consist of pairs of leaves combined by the original operation. Conversely, replacing each leaf of an original bracketing by a pair realizes its value in the first block with twice as many leaves. These are the two bounds on the even maximum; an odd tree with more than one leaf contributes only zero.

## Depends on

- [Bilinear systems and their growth rate](bilinear-systems-and-their-growth-rate.md)
- [Combinations of a specified number of seeds](combinations.md)

## Proof depends on

None.

## Sources

- Vuong Bui, “Growth of bilinear maps III: Decidability,” *Theoretical Computer Science* 1056 (2025), 115515, [doi:10.1016/j.tcs.2025.115515](https://doi.org/10.1016/j.tcs.2025.115515); [arXiv:2201.09850v3](https://arxiv.org/abs/2201.09850v3), §4, Proposition 1 and equation (6), in the nonnegative setting of §1.
