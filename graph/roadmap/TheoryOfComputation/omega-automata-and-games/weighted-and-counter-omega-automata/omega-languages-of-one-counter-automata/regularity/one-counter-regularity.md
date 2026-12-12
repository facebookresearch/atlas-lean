# Regularity for real-time Büchi one-counter automata is Π¹₂-complete

Fix $\Omega=\{a,b,E,A,B,F,0\}$. Let $\mathcal C_z$ be the nondeterministic real-time Büchi one-counter automaton of index $z\in\mathbb N$ over $\Omega$, and write $L(\mathcal C_z)$ for the set of infinite words it accepts. An ω-language is *ω-regular* if a finite-state nondeterministic Büchi automaton accepts it.

The index set

$$
\{z\in\mathbb N : L(\mathcal C_z)\text{ is ω-regular}\}
$$

is $\Pi^1_2$-complete: it belongs to $\Pi^1_2$, and every $\Pi^1_2$ subset of $\mathbb N$ reduces to it by a total computable injection.

## Depends on

- [Real-time Büchi one-counter automata](../real-time-buchi-one-counter-automata.md)
- [Büchi acceptance of an infinite word](../../../emptiness-of-b-chi-automata/mem-language-iff.md)
- [Analytical hierarchy and completeness under 1-reductions](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [A finite-state witness for regularity](finite-state-witness.md)
- [Equivalence of real-time Büchi one-counter automata](../inclusion-of-one-counter-omega-languages.md)
- [The one-counter alternative for regularity](one-counter-alternative.md)
- [Closure of Büchi automata under complementation](../../../boolean-closure-of-b-chi-automata/exists-buchi-compl.md)

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://www.numdam.org/item/ITA_2009__43_2_339_0.pdf), *RAIRO – Theoretical Informatics and Applications* **43** (2009), 339–364, Definitions 2.8–2.9 and pp. 351–352, Theorem 3.17.
