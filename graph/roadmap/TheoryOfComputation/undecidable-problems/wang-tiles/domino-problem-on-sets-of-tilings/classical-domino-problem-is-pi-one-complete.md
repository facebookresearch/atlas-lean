# The classical domino problem is $\Pi^0_1$-complete

Given a finite alphabet $A$ and a finite family $F$ of forbidden finite patterns on $\mathbb{Z}^2$, let
$X_F \subseteq A^{\mathbb{Z}^2}$ be the set of configurations that avoid every translate of every pattern in $F$.
The *classical domino problem* asks whether $X_F$ is nonempty.

**Theorem (Berger).** The set of yes-instances of the classical domino problem is $\Pi^0_1$-complete under computable
many-one reductions. The same is true when every forbidden pattern in $F$ consists of two nearest-neighbor cells: every
subshift of finite type can be computably recoded as one given by nearest-neighbor forbidden patterns without changing
whether it is empty.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)
- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Every recognizable predicate many-one reduces to the halting set](../../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)
- [$\Sigma_1$ is the class of recursively enumerable predicates](../../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)

## Expansion

This page becomes ready once:

- A page states a computable many-one reduction from the complement of the halting problem to the classical domino problem, using Berger's or Robinson's simulation of Turing-machine computations in nested square frames (proof prerequisite; not yet stated).

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and P. Vanier, "Decision problems on geometric tilings", *Theoretical Computer Science* 1067, article 115756, 2026, doi:10.1016/j.tcs.2026.115756; read in arXiv:2409.11739v2: Definition 1 and Theorem 2, including the nearest-neighbor recoding immediately after Theorem 2, with the numbering of that version.
