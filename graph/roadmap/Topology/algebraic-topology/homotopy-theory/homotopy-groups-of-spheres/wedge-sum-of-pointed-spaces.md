# Wedge sum of pointed spaces

Let $A$ be a set. For each $\alpha\in A$, let $X_\alpha$ be a topological space with a chosen point $x_\alpha$. Give the disjoint union $D=\bigsqcup_{\alpha\in A} X_\alpha$ the topology in which a set $U$ is open exactly when $\{x\in X_\alpha:(\alpha,x)\in U\}$ is open in $X_\alpha$ for every $\alpha$.

For $A\ne\varnothing$, the *wedge sum* $\bigvee_{\alpha\in A}(X_\alpha,x_\alpha)$ is the quotient of $D$ in which the points $(\alpha,x_\alpha)$ form one class and every other point forms a singleton class. Give it the quotient topology and take the common class as its basepoint. The inclusion of the $\alpha$-summand sends $x$ to $[(\alpha,x)]$. For $A=\varnothing$, the wedge is the one-point space, based at its only point.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Quotient set](../../../../SetTheory/sets-functions-relations/quotient-set.md)
- [Quotient topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)

## Sources

- J. P. May, [*A Concise Course in Algebraic Topology*](https://math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), University of Chicago Press, 1999, author's revised PDF, §§2.4 and 2.6, pp. 14 and 16 (pointed spaces and their one-point unions); §14.4, p. 110 (the quotient description in the additivity argument for nondegenerately based spaces).
- Mathlib, [`isOpen_sigma_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Constructions.lean#L1242-L1244), for the topology on the disjoint union.
- The empty-family convention agrees with [the wedge of based CW complexes](../../../not-yet-classified/based-cwcomplex/wedge.md), `BasedCWComplex.wedgeSummand` and `BasedCWComplex.wedge` in `MathlibExt.AlgebraicTopology.BasedCWComplex`.
