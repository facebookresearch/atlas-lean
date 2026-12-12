# Equivalence of non-guessing rational-weighted register automata is decidable

Fix either the equality atoms $(\mathbb{N},=)$ or the ordered rational atoms $(\mathbb{Q},<)$. A rational-weighted register automaton has finitely many control locations and finitely many registers, each containing an atom or the undefined marker; its input alphabet is a finite disjoint union of tagged copies of the atoms. Its initial, transition and final weight functions are equivariant, rational-valued and given by finite quantifier-free equality or order cases. It is non-guessing: only finitely many states have nonzero initial weight, and for each state and input letter only finitely many successor states have nonzero transition weight.

Given two such automata over the same tagged alphabet, it is decidable whether they assign the same rational number to every finite input word, where a word's value is the sum of the weights of all its nonzero runs. This is equality of the recognized weighted languages, not equality of runs or accepting paths.

For the proof, take the disjoint union and negate the final weights of the second automaton. If the resulting weighted language is nonzero, a short word witnesses this. Such a word uses only a bounded finite supply of atoms, so the bounded-support restriction reduces the question to equivalence of two finite rational-weighted automata.

## Depends on

- [Weighted orbit-finite automata and register representations](weighted-orbit-finite-automata.md)

## Proof depends on

- [Weighted orbit-finite automata and register representations](weighted-orbit-finite-automata.md)
- [Short distinguishing words for weighted orbit-finite automata](short-distinguishing-words-for-atom-automata.md)
- [Bounded-support equivalence for weighted orbit-finite automata reduces to the finite case](bounded-support-equivalence-for-weighted-orbit-finite-automata.md)
- [Equivalence of weighted automata over a field is decidable](../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/equivalence-of-weighted-automata-over-a-field.md)

## Remarks

The source's claims beyond the statement above. Theorem 3.5 says, “In particular, the equivalence problem is in ExpTime, and polynomial time when the atom dimension $k$ is fixed.” Its displayed running time uses only the number $n$ of state orbits and the largest support size $k$ of a state. Those parameters omit the size of the finite alphabet and of the finite descriptions of the weight functions, and the paper specifies neither an encoding nor the cost of field arithmetic. Even with $n$ and $k$ fixed, a finite alphabet and its transition description can be arbitrarily large. The complexity claim therefore does not give a runtime in the full input size; the corrected statement above fixes rational weights and the quantifier-free register representation and asserts decidability without that bound.

## Sources

- Mikołaj Bojańczyk, Joanna Fijalkow, Bartek Klin and Joshua Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), §3, Example 3.4 and Theorem 3.5, pp. 7–8 of the article PDF; §5, Lemmas 5.1 and 5.2 and the conclusion of the proof of Theorem 3.5, pp. 21–22.
