# Universality, inclusion and equivalence of infinitary rational relations are Π¹₂-complete

For relations between infinite words accepted by Büchi transducers, universality, cofiniteness, inclusion and equivalence are $\Pi^1_2$-complete, far above the first-level hardness that the reduction from Post's correspondence problem gives.

Let $(\mathcal T_z)_{z\in\mathbb N}$ be an effective enumeration of the Büchi transducers (two-tape Büchi automata) over the alphabet $\Omega'=\{a,b,E,A,B,F,0,C\}$ on both tapes, defining [infinitary rational relations](infinitary-rational-relations-and-omega-rational.md) $R(\mathcal T_z)\subseteq\Omega'^\omega\times\Omega'^\omega$.

**Theorem.** The following sets are $\Pi^1_2$-complete, with respect to the [analytical hierarchy](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md):
1. (universality) $\{z: R(\mathcal T_z)=\Omega'^\omega\times\Omega'^\omega\}$;
2. (cofiniteness) $\{z: R(\mathcal T_z)\text{ has finite complement}\}$;
3. (inclusion) $\{(y,z): R(\mathcal T_y)\subseteq R(\mathcal T_z)\}$;
4. (equivalence) $\{(y,z): R(\mathcal T_y)=R(\mathcal T_z)\}$.

The source also shows (Theorem 4.7) that deciding whether $R(\mathcal T_z)$ is synchronized rational, whether its complement is infinitary rational, whether it is accepted by a deterministic transducer and whether it is unambiguous are $\Pi^1_2$-complete.

## Depends on

- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [$\Pi^1_n$-completeness under injective reductions](../../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-complete.md)

## Proof depends on

- [Π¹₂ upper bounds for four problems about infinitary rational relations](pi12-upper-bounds-for-infinitary-rational-relations.md)
- [Universality of real-time Büchi one-counter automata is Π¹₂-complete](../../../../omega-automata-and-games/weighted-and-counter-omega-automata/omega-languages-of-one-counter-automata/universality-of-one-counter-omega-languages.md)
- [Cofiniteness of real-time Büchi one-counter languages is Π¹₂-complete](../../../../omega-automata-and-games/weighted-and-counter-omega-automata/omega-languages-of-one-counter-automata/cofiniteness-of-one-counter-omega-languages.md)
- [Inclusion and equivalence of real-time Büchi one-counter automata are Π¹₂-complete](../../../../omega-automata-and-games/weighted-and-counter-omega-automata/omega-languages-of-one-counter-automata/inclusion-of-one-counter-omega-languages.md)
- [Four reductions from one-counter languages to infinitary rational relations](one-counter-transducer-reductions.md) via the [two-tape coding](one-counter-transducer-coding.md).

## Sources

- [Olivier Finkel, *Highly Undecidable Problems For Infinite Computations*][finkel2009highly], *RAIRO – Theoretical Informatics and Applications* 43(2), 2009, 339–364, doi:[10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001). Journal numbering: Definitions 2.8–2.9 (p. 343); Theorems 3.9, 3.13 and 3.15 (pp. 349–351); Definition 4.1, Lemmas 4.2–4.3, Proposition 4.4, Lemma 4.5, Theorem 4.6 and its proof, and Theorem 4.7 (pp. 358–361).

[finkel2009highly]: https://www.numdam.org/item/ITA_2009__43_2_339_0.pdf
