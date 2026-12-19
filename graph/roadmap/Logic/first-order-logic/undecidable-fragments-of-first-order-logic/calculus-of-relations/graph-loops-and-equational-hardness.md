# Graph loops and the lower bound for positive equations with difference

The equational theory of [the positive calculus with reflexive transitive closure and difference](positive-and-existential-relation-terms.md), $\mathrm{PCoR}_{\{*,\bar I\}}$, is $\Pi^0_1$-hard.

That is, for every $\Pi^0_1$ set $A\subseteq\mathbb N$ there is a total computable map sending $n$ to an equation $t_n=s_n$ in this language such that $n\in A$ if and only if the equation holds in all relational models. There is no fixed bound on the number of relation letters allowed in an input equation.

## Depends on

- [Positive and existential relation terms with closure](positive-and-existential-relation-terms.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [The periodic domino problem on the integer plane is undecidable](periodic-domino-undecidability.md)
- [Eliminating an emptiness hypothesis from a relation inclusion](eliminating-an-emptiness-hypothesis.md)
- [Σ₁ is the class of recursively enumerable predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Every recognizable predicate many-one reduces to the halting set](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)

## Expansion

Use the halting reduction on the periodic domino page, not just its undecidability conclusion. Link the grid encoding and the elimination of its hypotheses. Check both directions: a periodic tiling must give a countermodel, and a countermodel must yield a periodic tiling.

For the route in the revised preprint, isolate the step from the four inverse constraints to emptiness hypotheses (Example 4.5 and Corollary 8.2). In particular, check how the graph loop $(u\cdot\bar I)\cap I$ is used for a constraint $u\le I$, and verify that no complement of a letter enters the output.

## Sources

- Y. Nakamura, *Undecidability of the Positive Calculus of Relations with Transitive Closure and Difference: Hypothesis Elimination Using Graph Loops*, RAMiCS 2024, [accepted paper](https://ramics-conf.github.io/2024/#accepted), [conference abstract](https://easychair.org/smart-program/AiML2024/2024-08-21.html#talk:267172) (equational complexity, graph loops and the periodic domino problem).
- Y. Nakamura, *Undecidability of the Emptiness Problem of Deterministic Propositional While Programs with Graph Loop: Hypothesis Elimination Using Loops*, [arXiv:2504.20415v2](https://arxiv.org/abs/2504.20415v2), 2026 revision, Section 1 (pp. 2–3, polarity of the reduction and comparison with RAMiCS), Section 2.4, Proposition 3.1, Proposition 4.1, Example 4.5 and the proof of Corollary 8.2 (pp. 36–37). This is a different proof of the lower bound, via deterministic while programs.
