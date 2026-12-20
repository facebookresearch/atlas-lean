# A finite-state witness for regularity

Let $\mathcal C_z$ be the nondeterministic real-time Büchi one-counter automaton of index $z\in\mathbb N$ over $\Omega=\{a,b,E,A,B,F,0\}$, and write $L(\mathcal C_z)$ for its accepted ω-language. Let $R_C$ be the set of indices for which **every transition** has counter increment zero. This is a decidable condition on the transition table, not a condition only on accepting runs.

For every $z$, the language $L(\mathcal C_z)$ is ω-regular (recognized by a finite-state Büchi automaton) if and only if

$$
\exists y\in R_C\quad L(\mathcal C_z)=L(\mathcal C_y).
$$

## Depends on

- [Real-time Büchi one-counter automata](../real-time-buchi-one-counter-automata.md)
- [Büchi acceptance of an infinite word](../../../emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof depends on

None.

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://www.numdam.org/item/ITA_2009__43_2_339_0.pdf), *RAIRO – Theoretical Informatics and Applications* **43** (2009), 339–364, p. 351, opening paragraph of the proof of Theorem 3.17.
