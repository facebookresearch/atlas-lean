# Regularity for Büchi pushdown automata is Π¹₂-complete

Let $P_z$ be the Büchi pushdown automaton of index $z\in\mathbb N$ in the usual effective numbering over $\Omega=\{a,b,E,A,B,F,0\}$. It has finite control and a finite stack alphabet. Its language $L(P_z)\subseteq\Omega^\omega$ consists of the words for which some run reads the entire infinite word and visits an accepting state infinitely often. The pushdown automaton need not read a letter at every transition.

The set

$$
\{z\in\mathbb N : L(P_z)\text{ is recognized by a finite-state Büchi automaton}\}
$$

is $\Pi^1_2$-complete under total computable injective reductions. The input to this regularity problem is a pushdown automaton presenting a context-free ω-language.

## Depends on

- [Pushdown automata](../../../../context-free-languages/grammars-and-pushdown-automata/pushdown-automata/pda.md)
- [Büchi acceptance of an infinite word](../../../emptiness-of-b-chi-automata/mem-language-iff.md)
- [Analytical hierarchy and completeness under 1-reductions](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [One-counter automata as pushdown automata](../real-time-buchi-one-counter-automata.md)
- [Regularity for real-time Büchi one-counter automata](one-counter-regularity.md)
- [Equivalence for Büchi pushdown automata](../inclusion-of-one-counter-omega-languages.md)

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://www.numdam.org/item/ITA_2009__43_2_339_0.pdf), *RAIRO – Theoretical Informatics and Applications* **43** (2009), 339–364, the discussion after Definition 3.5, Corollary 3.16, and p. 352, Corollary 3.18.
