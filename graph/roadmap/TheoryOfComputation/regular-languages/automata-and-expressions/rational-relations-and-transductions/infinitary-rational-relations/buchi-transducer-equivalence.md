# Equivalence of infinitary rational relations is Π¹₂-complete

Fix the alphabet $\Omega'=\{a,b,E,A,B,F,0,C\}$ and an effective enumeration $(\mathcal T_z)_{z\in\mathbb N}$ of two-tape Büchi automata over $\Omega'$ on both tapes. Write $R(\mathcal T_z)$ for the infinitary rational relation they accept. The automata are not required to be deterministic.

**Theorem.** The index set $\{(y,z)\in\mathbb N^2 : R(\mathcal T_y)=R(\mathcal T_z)\}$ is $\Pi^1_2$-complete in the effective analytical hierarchy, under computable one-one (injective) reductions (with pairs of indices coded as natural numbers).

## Proof sketch

Equality is inclusion in both directions. Each inclusion is $\Pi^1_2$, and a conjunction of two such formulas remains $\Pi^1_2$: pair their universal function variables and, separately, their existential function variables. For hardness, the simulation of a real-time Büchi one-counter language by a two-tape relation preserves and reflects equality. All pairs outside its coded slice are accepted independently of which source automaton was used. On that slice the two relations are equal exactly when the source languages agree. Thus the one-counter equivalence problem reduces to the transducer equivalence problem.

## Depends on

- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [Analytical hierarchy](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Inclusion of infinitary rational relations is Π¹₂-complete](buchi-transducer-inclusion.md)
- [Coding a real-time Büchi one-counter language by an infinitary rational relation](one-counter-language-to-buchi-transducer.md)
- [Equivalence of real-time Büchi one-counter languages](../../../../omega-automata-and-games/weighted-and-counter-omega-automata/omega-languages-of-one-counter-automata/inclusion-of-one-counter-omega-languages.md)

## Sources

- Olivier Finkel, “Highly Undecidable Problems For Infinite Computations,” *RAIRO – Theoretical Informatics and Applications* 43(2), 339–364 (2009), [doi:10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001); [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1), Theorem 4.6(4), Lemma 4.5 and the mutual-inclusion argument of Theorem 3.15(2).
