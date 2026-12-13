# Birkhoff's representation theorem for finite distributive lattices

Let $D$ be a finite distributive lattice with a least element $\bot$. An element $a\in D$ is *sup-irreducible* if $a$ is not minimal in $D$ (that is, $a\ne\bot$) and, for all $b,c\in D$, $a=b\sqcup c$ implies $a=b$ or $a=c$. Let $J(D)$ be the set of sup-irreducible elements of $D$, with the order of $D$, and let $\mathcal O(J(D))$ be the set of lower sets of $J(D)$ (subsets $I\subseteq J(D)$ with $y\le x\in I\Rightarrow y\in I$), ordered by inclusion. Then the map

$$D\to\mathcal O(J(D)),\qquad a\mapsto\{j\in J(D):j\le a\},$$

is an order isomorphism.

Since an order isomorphism between lattices preserves $\sqcup$ and $\sqcap$, the map is a lattice isomorphism onto $\mathcal O(J(D))$, whose operations are union and intersection. The companion statement for finite partial orders, that every finite partial order is recovered from its lattice of lower sets as the sup-irreducible lower sets, is [Birkhoff's representation theorem for finite partial orders](birkhoff-representation-theorem-for-finite-partial-orders.md).

## Context

Undergraduate-to-graduate lattice theory. Birkhoff's theorem, also called the fundamental theorem for finite distributive lattices, reduces finite distributive lattices to finite posets and is the standard way to realize a distributive lattice arising in combinatorics as a lattice of down-sets.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`OrderIso.lowerSetSupIrred`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Birkhoff.lean#L150 "OrderIso.lowerSetSupIrred"), in `Mathlib.Order.Birkhoff`, with `SupIrred` from `Mathlib.Order.Irreducible`.
- Garrett Birkhoff, *Rings of sets*, Duke Mathematical Journal 3 (1937), no. 3, 443–454. <https://doi.org/10.1215/s0012-7094-37-00334-x>
- Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2011, Section 3.4, Theorem 3.4.1. <https://doi.org/10.1017/CBO9781139058520>
