# Nonemptiness of effective half-lamp subshifts is $\Pi^0_1$-complete

Let $\mathcal H=(\mathbb Z/2)^{(-\mathbb N-1/2)}$ be the group of finite sets of negative half-integers under symmetric difference. A finite pattern over a finite alphabet $A$ is a map $p:D\to A$ with $D\subseteq\mathcal H$ finite.

An instance consists of $A$ and an index $e$ for a computably enumerable family of forbidden patterns. Here lamp sets are coded by increasing lists of positions and patterns by tables in lexicographic order of their arguments. A pattern is forbidden exactly when its code lies in the domain of the partial computable function with index $e$. Numbers that do not code patterns are ignored.

The effective $\mathcal H$-subshift consists of the configurations $x:\mathcal H\to A$ in which no forbidden pattern occurs at any translate: for each forbidden $p:D\to A$ and each $g\in\mathcal H$ there is some $h\in D$ with $x(g+h)\ne p(h)$. The *nonemptiness problem* asks whether this subshift contains a configuration.

**Theorem (Bartholdi and Salo).** The nonemptiness problem for effective $\mathcal H$-subshifts is $\Pi^0_1$-complete under computable many-one reductions.

## Depends on

- [Subshifts over groups](../../../equivalence-of-models/cellular-automata/group-foundations/subshifts-on-groups.md)
- [Finite patterns and cylinders](../../../equivalence-of-models/cellular-automata/group-foundations/finite-patterns-and-cylinders.md)
- [Enumerations of predicates](../../../computability/enumerators/enumerates.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability on encoded inputs](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Computable many-one reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Open sets in the product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Compactness of finite alphabets](../../../../Topology/compactness/finite-topological-space-compact.md)
- [Compactness of products of compact spaces](../../../../Topology/compactness/tychonoff-theorem.md)
- [The equivalence of $\Sigma^0_1$ and recursive enumerability](../../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Many-one reductions of recursively enumerable predicates to halting on zero](../../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)
- [A program with full or empty domain according to halting on input zero](../../../computability/undecidable-properties-of-programs/emptiness-and-equivalence-problems-for-programs/halts-on-zero-code.md)

## Sources

- Laurent Bartholdi and Ville Salo, "Shifts on the lamplighter group", *Transactions of the American Mathematical Society* (2026), doi:[10.1090/tran/9765](https://doi.org/10.1090/tran/9765); numbering as in arXiv:2402.14508v1, the definition of $\Pi^0_1$ before Corollary 6.5 and the proof of Corollary 6.5.
