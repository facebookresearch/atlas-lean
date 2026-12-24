# ALC with visibly pushdown paths and Self or nominals is undecidable

Concept satisfiability, decidable for ALC with visibly pushdown path expressions, becomes undecidable when the Self operator is added, and also when nominals are added; with nominals, already with the single non-regular language {rⁿsⁿ}.

**Theorem (Bednarczyk).** For the logics of the page on [ALC with visibly pushdown path expressions](../alc-with-visibly-pushdown-path-expressions.md):

1. the concept satisfiability problem for $\mathcal{ALC}^{\mathsf{Self}}_{vpl}$ is undecidable, even if only visibly pushdown languages that are encodings of languages of deterministic one-counter automata are allowed in concepts (Theorem 3.5 of the source);
2. the concept satisfiability problem for $\mathcal{ALCO}_{vpl}$ is undecidable, even if the languages allowed in concepts are restricted to $r, s, r^+, s^+, r^*, s^*, (r + s)^*, (r + s)^+$ and $r^\# s^\#$ (Theorem 4.15).

Without Self and nominals, concept satisfiability for $\mathcal{ALC}_{vpl}$ is 2EXPTIME-complete. The source also recalls that $\mathcal{ALC}_{vpl}$ with inverse roles, and with role hierarchies, is undecidable (its Corollaries 2.3 and 2.4), and shows that entailment of queries with atoms using $r^\# s^\#$ over ALC TBoxes is undecidable.

## Depends on

- [ALC with visibly pushdown path expressions](../alc-with-visibly-pushdown-path-expressions.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Self-concept satisfiability detects a common nonempty one-counter word](one-counter-intersection-reduction.md)
- [White-bordered rectangle tiling systems](white-bordered-rectangle-tilings.md)

## Expansion

*Part 1.* The [intersection reduction](one-counter-intersection-reduction.md) gives the satisfiability equivalence for common nonempty words, using the [acceptance concept](one-counter-acceptance-concept.md) and [path-marking lemma](one-counter-path-marking.md). The remaining prerequisites are the effective construction of the decorated visibly pushdown encodings (Lemma 3.1), closure of deterministic one-counter languages under complement, separate treatment of the empty word for unrestricted intersection non-emptiness, and Valiant's undecidability theorem for that problem.

*Part 2.* The [rectangle tiling definition](white-bordered-rectangle-tilings.md) specifies the source problem, not its undecidability. The remaining steps are the undecidability of solvability for this white-bordered rectangle variant; the construction of $C_{\mathcal D}$ and its characterization by $\mathcal D$-metricobras (Lemma 4.11); the passage from a metricobra to a snake (Lemma 4.13) and from a snake to a tiling (Lemma 4.4); and the converse construction from a tiling to a snake and then to a metricobra (Lemmas 4.3 and 4.12). Together these steps yield the solvability–satisfiability equivalence of Lemma 4.14.

## Sources

- B. Bednarczyk, "Exploring non-regular extensions of propositional dynamic logic with description-logics features", *Logical Methods in Computer Science* 20(2), paper 7, 2024, <https://doi.org/10.46298/lmcs-20(2:7)2024>; read as arXiv:2307.09913v5, <https://arxiv.org/abs/2307.09913v5>: Section 2 (Corollaries 2.3 and 2.4), Section 3 (Lemma 3.4, Theorem 3.5) and Section 4 (Lemmas 4.4, 4.11 and 4.13, Theorem 4.15).
