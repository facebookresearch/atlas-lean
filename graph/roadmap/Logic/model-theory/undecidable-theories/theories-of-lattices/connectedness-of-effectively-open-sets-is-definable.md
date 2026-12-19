# Connectedness of effectively open subsets of real space is first-order definable from inclusion

In the lattice of effectively open subsets of $\mathbb R^n$, the connected sets and the connected components of a set are first-order definable from inclusion alone.

For a countably based space $X$ with a numbering $\beta$ of a base, a set is *effectively open* if it is $\bigcup\{\beta(a) \mid a \in W_i\}$ for a computably enumerable set $W_i$; for $\mathbb R^n$ the base consists of the open balls with rational centers and radii. Write $\Sigma^0_1(\mathbb R^n)$ for the lattice of these sets under inclusion.

**Corollary (Kudinov and Selivanov).** There are first-order formulas $\mathrm{CON}(U)$ and $\mathrm{CMP}(U, V)$ in the signature $\{\subseteq\}$ such that for all $n \ge 1$ and $U, V \in \Sigma^0_1(\mathbb R^n)$: $\Sigma^0_1(\mathbb R^n) \models \mathrm{CON}(U)$ iff $U$ is connected, and $\Sigma^0_1(\mathbb R^n) \models \mathrm{CMP}(U, V)$ iff $U$ is a connected component of $V$.

## Depends on

- [Standard enumeration of the recursively enumerable sets](../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Heine–Borel theorem](../../../../Topology/metric-spaces/heine-borel.md), for compactness of bounded closed sets

## Proof sketch

Each component of an effectively open Euclidean set is effectively open (Lemma 4.3): start with a rational point in the component and enumerate rational balls reachable by chains of overlapping rational balls with closures inside the set. A computable point is represented by the coatom that is its open complement: the maximal proper effectively open sets are exactly those complements. Membership of the represented point in $U$ can be expressed by asking that the join of $U$ and that coatom be the top element.

The paper first defines boundedness for effectively closed sets, represented by their effectively open complements. A bounded closed set $B$ is connected if and only if it has no separation by two disjoint effectively open sets meeting and covering it: a topological separation can be replaced by two finite unions of rational balls by compactness. Using that predicate, $\mathrm{CON}(U)$ says any two computable points in $U$ belong to a bounded, connected effectively closed $B\subseteq U$. A polygonal path with computable endpoints and rational intermediate vertices supplies $B$ when $U$ is connected. In a disconnected $U$ two different components contain rational witnesses but no such $B$. For $\mathrm{CMP}(U,V)$ require a nonempty maximal connected effectively open subset of $V$; Lemma 4.3 ensures the actual components are present in the lattice.

## Expansion

Link the source's definitions of effectively closed isolated sets, finite sets of computable points, and boundedness (the formulas $\widetilde{Iso}$, $\widetilde{Fin}$ and $Bound_\Pi$). The nontrivial converse for $\widetilde{Fin}$ uses a limitwise-monotone computable function eventually dominating every total computable function. Separate that step and the effective closed-ball enumeration of Lemma 4.3.

## Sources

- O. Kudinov and V. Selivanov, "First Order Theories of Some Lattices of Open Sets", *Logical Methods in Computer Science* 13(3), 2017, paper 16, pp. 1–18, <https://doi.org/10.23638/LMCS-13(3:16)2017>; read as arXiv:1705.04564v3, <https://arxiv.org/abs/1705.04564v3>: Lemma 4.3, the proof of Theorem 4.4 (the formulas $\mathrm{CON}$ and $\mathrm{CMP}$) and Corollary 4.5.
