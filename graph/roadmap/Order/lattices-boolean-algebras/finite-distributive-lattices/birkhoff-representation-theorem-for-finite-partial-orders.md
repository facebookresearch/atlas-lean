# Birkhoff's representation theorem for finite partial orders

Let $P$ be a finite partial order and let $\mathcal O(P)$ be the set of lower sets of $P$ (subsets $I\subseteq P$ with $y\le x\in I\Rightarrow y\in I$), ordered by inclusion. A lower set $I$ is *sup-irreducible* in $\mathcal O(P)$ if $I\ne\varnothing$ and, for all lower sets $I_1,I_2$, $I=I_1\cup I_2$ implies $I=I_1$ or $I=I_2$. Then the map

$$P\to\{I\in\mathcal O(P):I\text{ is sup-irreducible}\},\qquad x\mapsto\{y\in P:y\le x\},$$

is an order isomorphism onto the sup-irreducible lower sets, ordered by inclusion.

In particular $P$ is determined up to isomorphism by the lattice $\mathcal O(P)$. Together with [Birkhoff's representation theorem for finite distributive lattices](birkhoff-representation-theorem-for-finite-distributive-lattices.md), this makes $P\mapsto\mathcal O(P)$ a bijection between isomorphism classes of finite partial orders and of nonempty finite distributive lattices.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`OrderIso.supIrredLowerSet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Birkhoff.lean#L118 "OrderIso.supIrredLowerSet"), in `Mathlib.Order.Birkhoff`, with `SupIrred` from `Mathlib.Order.Irreducible`.
- Garrett Birkhoff, *Rings of sets*, Duke Mathematical Journal 3 (1937), no. 3, 443–454. <https://doi.org/10.1215/s0012-7094-37-00334-x>
- Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2011, Section 3.4, Theorem 3.4.1. <https://doi.org/10.1017/CBO9781139058520>
