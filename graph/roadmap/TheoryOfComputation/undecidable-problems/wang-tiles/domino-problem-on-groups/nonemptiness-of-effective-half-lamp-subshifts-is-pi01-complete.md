# Nonemptiness of effective half-lamp subshifts is $\Pi^0_1$-complete

Let $\mathcal H=(\mathbb Z/2)^{(-\mathbb N-1/2)}$. An effective $\mathcal H$-subshift over a finite alphabet is given by a computable enumeration of forbidden finite patterns. Its *nonemptiness problem* asks, from such an enumeration, whether at least one configuration avoids every forbidden pattern.

**Theorem.** The nonemptiness problem for effective $\mathcal H$-subshifts is $\Pi^0_1$-complete under computable many-one reductions.

Membership in $\Pi^0_1$ follows because emptiness has a finite witness: by compactness, at some finite stage and on some finite subgroup, the enumerated forbidden patterns exclude every coloring. Hardness maps non-halting computations to effective subshifts that have a globally admissible configuration.

## Depends on

- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

Introduce effective subshifts on a computable locally finite group, their indices by enumerators of forbidden patterns, and the compactness semidecision for emptiness. Then give the uniform reduction from the complement of the halting problem to nonemptiness. The source calls this completeness "by definition" in the proof of Corollary 6.5 and gives no separate proof.

## Sources

- Laurent Bartholdi and Ville Salo, "Shifts on the lamplighter group", *Transactions of the American Mathematical Society* (2026), doi:[10.1090/tran/9765](https://doi.org/10.1090/tran/9765); numbering as in arXiv:2402.14508v1, the definition of $\Pi^0_1$ before Corollary 6.5 and the proof of Corollary 6.5.
