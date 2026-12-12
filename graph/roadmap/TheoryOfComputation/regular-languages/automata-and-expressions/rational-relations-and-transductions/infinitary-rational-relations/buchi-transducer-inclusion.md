# Inclusion of infinitary rational relations is Π¹₂-complete

Fix the alphabet $\Omega'=\{a,b,E,A,B,F,0,C\}$ and an effective enumeration $(\mathcal T_z)_{z\in\mathbb N}$ of two-tape Büchi automata over $\Omega'$ on both tapes. Write $R(\mathcal T_z)$ for the infinitary rational relation they accept.

**Theorem.** The index set $\{(y,z)\in\mathbb N^2 : R(\mathcal T_y)\subseteq R(\mathcal T_z)\}$ is $\Pi^1_2$-complete in the effective analytical hierarchy, under computable one-one (injective) reductions (with pairs of indices coded as natural numbers).

## Proof sketch

Quantify universally over a pair of infinite words and a run code for $\mathcal T_y$. There must exist a run code for $\mathcal T_z$ such that, if the former code gives an accepting run on this pair, then the latter does too. Run validity, full consumption of both words and the Büchi condition are arithmetical given those codes. Combining the universal function variables gives a $\Pi^1_2$ formula.

For hardness, apply the simulation separately to both input automata. Between the two output relations, the only potentially different pairs are $(h(x),\alpha)$ for a source word $x$. Such a pair is accepted exactly when the corresponding source automaton accepts $x$; hence the simulation preserves and reflects inclusion. The source inclusion problem for real-time Büchi one-counter automata is $\Pi^1_2$-complete.

## Depends on

- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [Analytical hierarchy](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Coding a real-time Büchi one-counter language by an infinitary rational relation](one-counter-language-to-buchi-transducer.md)
- [Inclusion of real-time Büchi one-counter languages](../../../../omega-automata-and-games/weighted-and-counter-omega-automata/omega-languages-of-one-counter-automata/inclusion-of-one-counter-omega-languages.md)

## Sources

- Olivier Finkel, “Highly Undecidable Problems For Infinite Computations,” *RAIRO – Theoretical Informatics and Applications* 43(2), 339–364 (2009), [doi:10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001); [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1), Theorem 4.6(3), Lemma 4.5 and the run-quantifier argument of Theorem 3.15(1).
