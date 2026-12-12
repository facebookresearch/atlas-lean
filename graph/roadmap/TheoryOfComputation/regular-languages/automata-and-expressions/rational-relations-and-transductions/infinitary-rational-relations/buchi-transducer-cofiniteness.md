# Cofiniteness of infinitary rational relations is Π¹₂-complete

Fix the alphabet $\Omega'=\{a,b,E,A,B,F,0,C\}$ and an effective enumeration $(\mathcal T_z)_{z\in\mathbb N}$ of two-tape Büchi automata over $\Omega'$ on both tapes. Write $R(\mathcal T_z)$ for the infinitary rational relation they accept.

**Theorem.** The index set

$$
\{z\in\mathbb N : (\Omega'^\omega\times\Omega'^\omega)\setminus R(\mathcal T_z)\text{ is finite}\}
$$

is $\Pi^1_2$-complete in the effective analytical hierarchy, under computable one-one (injective) reductions.

## Proof sketch

The complement is finite exactly when every sequence of pairwise distinct pairs of infinite words contains a pair in $R(\mathcal T_z)$. One function codes the sequence, and the existential function codes a run for some member of the sequence. Checking pairwise distinctness asks, for each pair of *distinct* indices, for a differing letter on at least one tape; this uses only number quantifiers. Checking the run is arithmetical as well: it must follow the transitions, consume both words in full, and visit an accepting state infinitely often. An existential number quantifier selects the sequence member. This gives a $\Pi^1_2$ formula.

For hardness, apply Finkel's simulation to a real-time Büchi one-counter automaton $\mathcal C_z$ over $\Omega=\Omega'\setminus\{C\}$. The complement of the output relation consists exactly of $(h(x),\alpha)$ for $x\in\Omega^\omega\setminus L(\mathcal C_z)$. The injectivity of $h$ preserves and reflects finiteness, so the one-counter cofiniteness index set reduces to this one.

## Depends on

- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [Analytical hierarchy](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Coding a real-time Büchi one-counter language by an infinitary rational relation](one-counter-language-to-buchi-transducer.md)
- [Cofiniteness clause for real-time Büchi one-counter automata](../../../../omega-automata-and-games/weighted-and-counter-omega-automata/omega-languages-of-one-counter-automata/universality-of-one-counter-omega-languages.md)

## Sources

- Olivier Finkel, “Highly Undecidable Problems For Infinite Computations,” *RAIRO – Theoretical Informatics and Applications* 43(2), 339–364 (2009), [doi:10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001); [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1), Theorem 4.6(2), Lemma 4.5 and the sequence argument in Theorem 3.13.
