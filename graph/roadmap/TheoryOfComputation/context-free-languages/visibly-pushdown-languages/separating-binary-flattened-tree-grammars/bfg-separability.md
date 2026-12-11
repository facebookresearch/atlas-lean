# Regular separability of binary flattened tree grammars is undecidable

Given two binary flattened tree grammars $H_1,H_2$ over the same finite alphabet of letters and brackets, with the promise that $L(H_1)\cap L(H_2)=\varnothing$, no algorithm decides whether a regular word language $R$ satisfies

$$
L(H_1)\subseteq R \qquad\text{and}\qquad L(H_2)\cap R=\varnothing.
$$

The separator reads the bracketed words themselves, not trees with a tree automaton.

## Proof idea

Kopczyński reduces regular separation of disjoint context-free languages to this problem. The reduction starts with grammars in Chomsky normal form whose languages contain no words of length zero or one. Apply the same bracket-and-filler construction to each grammar. Erasing the brackets gives back the original languages, so disjointness is preserved. A separator for the original words lifts along erasure; conversely, a separator for the bracketed words yields a separator for the originals. A decision procedure for the bracketed grammars would therefore decide the context-free separation problem.

## Depends on

- [Binary flattened tree grammars](../binary-flattened-tree-grammars-and-regular-separ.md)
- [Regular separation of two word languages](regular-separation.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of regular separation for disjoint context-free languages](cfg-separability.md)
- [Chomsky normal form theorem](../../grammars-and-pushdown-automata/chomsky-normal-form/exists-chomsky-normal-form.md)
- [Bracket erasure recovers the original language](bracket-erasure.md)
- [Lifting a regular separator by bracket erasure](lifting-separators.md)
- [Recovering a separator for the original grammars](reflecting-separators.md)

## Sources

- E. Kopczyński, “Invisible Pushdown Languages”, *LICS 2016*, pp. 867–872, [doi:10.1145/2933575.2933579](https://doi.org/10.1145/2933575.2933579); [arXiv:1511.00289v1](https://arxiv.org/abs/1511.00289v1), Definition 2.1, Problems 2.2–2.3, Theorem 2.4, and §3, especially Lemma 3.1 and Theorem 3.2.
