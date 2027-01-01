# Universality of a state of a multi-tape automaton is undecidable

No algorithm decides, for a multi-tape automaton and one of its states, whether every configuration is accepted from that state,
already for two-tape automata with three states.

**Theorem.** Given a $d$-tape automaton $\mathcal{M}$ and a state $q$ of $\mathcal{M}$, in the sense of
[multi-tape automata on infinite words](multi-tape-automata-on-infinite-words.md), it is undecidable whether $q$ is [universal](is-universal.md).
The problem remains undecidable when restricted to $2$-tape automata with $3$ states. Automata with a chosen state are coded by natural numbers through a fixed coding computable in both directions.

In the restricted version $d = 2$ and the number of states is $3$, but the alphabets and the transitions are part of the input.

## Remarks

The source's claims beyond the statement above.

- The source proves that, given a $d$-dimensional affine graph-directed iterated function system with rational coefficients and one of its states $q$, it is undecidable whether the attractor $X_q$ equals $[0, 1]^d$, already for $2$-dimensional systems with $3$ states (Section 4, Theorem 4.1, p. 9).

## Depends on

- [Multi-tape automata on infinite words](multi-tape-automata-on-infinite-words.md)
- [Universal states](is-universal.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The prefix Post correspondence problem is undecidable](prefix-pcp-is-undecidable.md): for the problem the reduction starts from.
- [Universality of a two-tape automaton built from a prefix Post correspondence instance](universality-of-a-two-tape-automaton-built-from-a-prefix-pcp.md): for the reduction from the prefix problem.
- [Decidability by multi-stack machines is closed under complement](../../../computability/decidable-and-recognizable-predicates/not.md): for passing to instances without a solution.
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md): for that computable reduction.
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): for carrying undecidability along it.

## Sources

- T. Jolivet and J. Kari, "Undecidable properties of self-affine sets and multi-tape automata", in *Mathematical Foundations of Computer Science 2014*, Lecture Notes in Computer Science 8634, pp. 352–364, Springer, 2014, doi:10.1007/978-3-662-44522-8_30 (not read; unverified); read in arXiv:1401.0705v2, whose numbering is used: Theorem 2.5 with its proof (Section 2.3, pp. 4–5), Lemma 2.3 (prefix Post correspondence problem, Section 2.2, p. 3) and Theorem 4.1 (attractors equal to the unit cube, Section 4, p. 9).
