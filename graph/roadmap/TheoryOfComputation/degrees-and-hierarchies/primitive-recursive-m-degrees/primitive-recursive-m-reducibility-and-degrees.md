# Primitive recursive m-reducibility and the primitive recursive m-degrees

For sets $A,B\subseteq\mathbb N$, $A$ is *primitively recursively $m$-reducible* to $B$, written $A\le^{pr}_m B$, if some primitive recursive function $f$ satisfies $x\in A\iff f(x)\in B$ for every $x$. This relation is a preorder, its equivalence classes are the *primitive recursive $m$-degrees*, and $\deg^{pr}_m(A)$ denotes the class of $A$.

The structure $\mathbf C^{pr}_m$ consists of the degrees of the computable sets other than $\emptyset$ and $\mathbb N$, [partially ordered](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md) by $\deg^{pr}_m(A)\le\deg^{pr}_m(B)$ when $A\le^{pr}_m B$. It is an upper semilattice in which the [least upper bound](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md) of $\deg^{pr}_m(A)$ and $\deg^{pr}_m(B)$ is $\deg^{pr}_m(A\oplus B)$, where $A\oplus B=\{2x:x\in A\}\cup\{2x+1:x\in B\}$; it is written $\vee$. Its least element $0$ is the degree of the primitive recursive sets other than $\emptyset$ and $\mathbb N$. For degrees $b$ and $c$, the condition $b\wedge c=0$ abbreviates "$0$ is the only common lower bound of $b$ and $c$"; like $0$, it is definable from the order.

## Remarks

The source's claims beyond the statement above. Kalmurzayev, Bazhenov and Iskakov note that a standard argument shows that $\mathbf C^{pr}_m$ is distributive (Lemma 1.1).

## Depends on

- [Quotient set: the set of equivalence classes](../../../SetTheory/sets-functions-relations/quotient-set.md)
- [Partially ordered set](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

None.

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, "Undecidability of the degree structure of primitive recursive $m$-reducibility", *Journal of Logic and Computation* 35(4), article exae074, 2025, doi:10.1093/logcom/exae074; read in arXiv:2311.15253v1, titled "A note on the degree structure of primitive recursive m-reducibility", <https://arxiv.org/abs/2311.15253v1>: Section 1 for the reducibility and $\mathbf C^{pr}_m$, with Lemma 1.1; Proposition 3.6 and the proof of Lemma 3.5 for the join and the notation $b\wedge c=0$.
