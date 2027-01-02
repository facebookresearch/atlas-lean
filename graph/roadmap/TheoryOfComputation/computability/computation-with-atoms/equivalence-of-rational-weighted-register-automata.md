# Equivalence of effectively presented rational-weighted orbit-finite automata is decidable

Fix either the equality atoms $(\mathbb{N},=)$ or the ordered rational atoms $(\mathbb{Q},<)$. An effectively presented rational-weighted orbit-finite automaton has orbit-finite sets of states and input letters given by a finite representation such as the set-builder or $G$-set representations of Section 2 of the source. The representation supports the basic orbit-finite operations and enumeration of the elements supported by a supplied finite set of atoms. The equivariant initial, transition and final weight functions have effective finite descriptions with rational values. The automaton is non-guessing: only finitely many states have nonzero initial weight, and for each state and input letter only finitely many successor states have nonzero transition weight.

Given two such automata over the same effectively presented orbit-finite input alphabet, it is decidable whether they assign the same rational number to every finite input word, where a word's value is the sum of the weights of all its nonzero runs. This is equality of the recognized weighted languages, not equality of runs or accepting paths.

The weighted register model is a specialization: it has finitely many control locations and registers containing atoms or the undefined marker, its alphabet is a finite disjoint union of tagged copies of the atoms, and its rational-valued weight functions are given by finite quantifier-free equality or order cases.

For the decision procedure, take the disjoint union and negate the final weights of the second automaton. Let $L$ be the integer bound on the length of a distinguishing word, and let $d$ bound the size of a support of one input letter. A word of length at most $L$ is supported by at most $Ld$ atoms. Choose a set $B$ of $\max(1,Ld)$ atoms, enumerate from the finite representations all states and letters supported by $B$, and evaluate the finite weight descriptions on them. The bounded-support reduction yields two finite rational-weighted automata, whose equivalence is decidable.

## Depends on

- [Weighted orbit-finite automata and register representations](weighted-orbit-finite-automata.md)

## Proof depends on

- [Weighted orbit-finite automata and register representations](weighted-orbit-finite-automata.md)
- [Short distinguishing words for weighted orbit-finite automata](short-distinguishing-words-for-atom-automata.md)
- [Bounded-support equivalence for weighted orbit-finite automata reduces to the finite case](bounded-support-equivalence-for-weighted-orbit-finite-automata.md)
- [Equivalence of weighted automata over a field is decidable](../../automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/equivalence-of-weighted-automata-over-a-field.md)

## Remarks

The source's claims beyond the statement above. Theorem 3.5 reports an exponential-time bound in general and a polynomial bound at fixed atom dimension $k$. Its displayed running time uses only the number $n$ of state orbits and the largest support size $k$ of a state. Those parameters omit the size of the finite alphabet and of the finite descriptions of the weight functions, and the paper does not fix a full input-size and arithmetic-cost model. Even with $n$ and $k$ fixed, a finite alphabet and its transition description can be arbitrarily large. The displayed formula therefore does not give a runtime in the full input size. The statement above records decidability without transferring that complexity classification; it does not rule out an ExpTime upper bound under a separately specified encoding and cost model.

## Sources

- Mikołaj Bojańczyk, Joanna Fijalkow, Bartek Klin and Joshua Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), §2, finite representations of orbit-finite sets, pp. 5–6 of the article PDF; §3, Example 3.4 and Theorem 3.5, pp. 7–8; §5, Lemmas 5.1 and 5.2 and the conclusion of the proof of Theorem 3.5, pp. 21–22.
