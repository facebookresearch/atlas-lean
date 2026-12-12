# Universality of infinitary rational relations is Π¹₂-complete

Fix the alphabet $\Omega'=\{a,b,E,A,B,F,0,C\}$ and an effective enumeration $(\mathcal T_z)_{z\in\mathbb N}$ of two-tape Büchi automata over $\Omega'$ on both tapes. Write $R(\mathcal T_z)$ for the infinitary rational relation they accept.

**Theorem.** The index set $\{z\in\mathbb N : R(\mathcal T_z)=\Omega'^\omega\times\Omega'^\omega\}$ is $\Pi^1_2$-complete in the effective analytical hierarchy, under computable one-one (injective) reductions.

## Proof sketch

Universality quantifies over every pair of infinite words and then asks for a code for an accepting run. Given these functions, acceptance is arithmetical: the steps must be legal and consecutive from the initial state, the concatenated finite labels must match both input words and have unbounded length on *each* tape, and visits to accepting states must be unbounded in the step index. The two word variables can be coded by one function, so this is a $\Pi^1_2$ formula.

For hardness, use the injective index map from real-time Büchi one-counter automata to the two-tape automata. Its output relation accepts every pair off the coded slice. On the slice $(h(x),\alpha)$, it accepts exactly the words $x$ that the source automaton accepts. The two-tape relation is therefore universal exactly when the source language is, which transfers $\Pi^1_2$-hardness.

## Depends on

- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [Analytical hierarchy](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Coding a real-time Büchi one-counter language by an infinitary rational relation](one-counter-language-to-buchi-transducer.md)
- [Universality of real-time Büchi one-counter automata](../../../../omega-automata-and-games/weighted-and-counter-omega-automata/omega-languages-of-one-counter-automata/universality-of-one-counter-omega-languages.md)

## Sources

- Olivier Finkel, “Highly Undecidable Problems For Infinite Computations,” *RAIRO – Theoretical Informatics and Applications* 43(2), 339–364 (2009), [doi:10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001); [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1), Definition 4.1, Theorem 4.6(1), Lemma 4.5 and the run-quantifier argument of Theorem 3.9.
