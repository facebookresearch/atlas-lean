# Weighted orbit-finite automata and register representations

A weighted orbit-finite automaton assigns a field value to a word by adding the weights of its runs. Its states may be infinite in number; a finiteness condition on nonzero branches keeps each word value a finite sum.

Fix an oligomorphic atom structure (its automorphism group has finitely many orbits on tuples of each fixed finite arity) and a field $K$ with trivial action. Take orbit-finite sets of states $Q$ and letters $\Sigma$, and finitely supported functions $I,F:Q\to K$ and $D:Q\times\Sigma\times Q\to K$. Only finitely many $q$ may have $I(q)\ne0$. For every fixed state and letter, only finitely many successor states may have nonzero transition weight. There is **no** corresponding finiteness restriction on nonzero final weights. For a word $a_1\cdots a_m$, sum, over runs with nonzero contribution, the products

$$
I(q_0)\,D(q_0,a_1,q_1)\cdots D(q_{m-1},a_m,q_m)\,F(q_m).
$$

At length zero the transition product is one. The weighted register presentation has finitely many control locations, each paired with $k$ registers containing atoms or the undefined marker, and an alphabet of finitely many tagged copies of the atoms. Its weight functions are equivariant. Over equality and ordered atoms their cases have finite descriptions by equality or order types.

## Depends on

- [Nominal set](../../../ComputerScience/programming-language-semantics/nominal-sets/nominal-set.md)
- [Orbit Finite](../../../ComputerScience/programming-language-semantics/nominal-sets/orbit-finite.md)
- [Nondeterministic nominal automaton](../../undecidable-problems/automata-over-data-and-structures/nominal-automata/nominal-automata-and-residual-nominal-automata.md)
- [Weighted automata over a semiring](../../automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/weighted-automata-over-a-semiring.md)

## Proof depends on

None.

## Sources

- Mikołaj Bojańczyk, Joanna Fijalkow, Bartek Klin and Joshua Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), §3, Definition 3.1 and Example 3.4.
