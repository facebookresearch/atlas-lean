# Sylow subgroups of symmetric groups of prime-power degree

Let $p$ be prime and let $C$ be a group of order $p$. Form groups $W_k$ starting with $W_0=1$ and taking $W_{k+1}=W_k\wr_C C$, where the top copy of $C$ permutes the $p$ coordinates by its regular action on itself. For any integer $n\ge 0$ and any set $X$ with $p^n$ elements, every [Sylow $p$-subgroup](../../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md) of $\operatorname{Sym}(X)$ is isomorphic to $W_n$.

## Remarks

The factor $C$ is [cyclic of order $p$](../../../group-basics/cyclic-groups/group-of-prime-order-is-cyclic.md). The [wreath product](permutational-wreath-product.md) always uses $p$ coordinates: the top group is the new factor, not the previously constructed group.

## Sources

- E. Giannelli and S. Law, [“Sylow branching trees for symmetric groups”](https://flore.unifi.it/bitstream/2158/1450352/1/SBT-3Mar25-final.pdf), *Trans. Amer. Math. Soc.* 378 (2025), 7733–7776, §3, accepted manuscript p. 8, paragraph immediately after Lemma 3.2.
- The mathlib Community, *mathlib4* at the pinned revision: [`Sylow.mulEquivIteratedWreathProduct`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/RegularWreathProduct.lean#L242 "Sylow.mulEquivIteratedWreathProduct").
