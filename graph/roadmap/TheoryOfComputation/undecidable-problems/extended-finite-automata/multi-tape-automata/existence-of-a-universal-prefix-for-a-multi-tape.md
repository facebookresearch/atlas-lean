# Existence of a universal prefix for a multi-tape automaton is undecidable

No algorithm decides whether a given state of a given multi-tape automaton has a universal prefix, already for two-tape automata
with three states.

**Theorem.** Given a $d$-tape automaton $\mathcal{M}$ and a state $q$ of $\mathcal{M}$, in the sense of
[multi-tape automata on infinite words](multi-tape-automata-on-infinite-words.md), it is undecidable whether $q$ admits a
[universal prefix](is-universal-prefix.md), that is, a finite word $x$ such that $xy$ is $q$-accepted for every infinite configuration $y$. The problem
remains undecidable when restricted to $2$-tape automata with $3$ states.

The source also records that, given a $2$-tape automaton with $3$ states and two states $q, r$, it is undecidable whether $q$
and $r$ have a common universal prefix. Through the associated graph-directed iterated function systems this gives the
undecidability of whether a self-affine attractor has empty interior.

## Depends on

- [Multi-tape automata on infinite words](multi-tape-automata-on-infinite-words.md)
- [Universal prefixes](is-universal-prefix.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The prefix Post correspondence problem is undecidable](prefix-pcp-is-undecidable.md)
- [From prefix PCP to a three-state automaton](prefix-pcp-to-three-state-automaton.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../computability/decidable-and-recognizable-predicates/not.md)

## Sources

- T. Jolivet and J. Kari, "Undecidable properties of self-affine sets and multi-tape automata", in *Mathematical Foundations of Computer Science 2014*, Lecture Notes in Computer Science 8634, pp. 352–364, Springer, 2014, doi:10.1007/978-3-662-44522-8_30; numbering of the version arXiv:1401.0705v2: Theorem 2.6 with its proof, Remark 2.7 (common universal prefixes) and Theorem 4.2 (attractors with empty interior).
