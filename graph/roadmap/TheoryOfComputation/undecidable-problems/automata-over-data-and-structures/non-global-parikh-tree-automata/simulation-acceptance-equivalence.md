# A two-counter machine accepts exactly when its simulation generates a tree

For every [two-counter machine](two-counter-machine-acceptance.md) $M=(Q,q_0,F,T)$, let $\mathcal A_M$ be its [three-counter simulation automaton](three-counter-simulation-automaton.md). Then

$$
L(\mathcal A_M)\ne\varnothing
\quad\Longleftrightarrow\quad
\exists f\in F,\quad (q_0,0,0)\Rightarrow_M^*(f,0,0).
$$

The left side asks for some finite tree generated from the initial state with all three counters zero. The right side asks for some finite machine computation, including a computation of length zero.

## Proof sketch

Herrmann and Osterholzer argue by induction on the lengths of computations. A unary increment continues the simulated computation; a binary decrement or zero test continues it on the right and checks its enabling condition on the left. The decrement checker receives the updated vector; the zero-test checker receives the unchanged one. A simulated final state can produce a leaf only on the diagonal, where both represented counters are zero. The proof also uses that a common unit shift of the three counters preserves a computation in a one-hole context.

## Depends on

- [Two-counter machines and zero-to-zero acceptance](two-counter-machine-acceptance.md)
- [The three-counter simulation automaton](three-counter-simulation-automaton.md)

## Proof depends on

- [The decrement checker recognizes a nonnegative counter difference](decrement-checker.md)
- [The zero-test checker recognizes equality with the offset](zero-test-checker.md)
- [A common unit shift preserves one-hole simulation computations](diagonal-shift-of-a-simulation.md)

## Sources

- L. Herrmann and J. Osterholzer, [“Non-Global Parikh Tree Automata”](https://doi.org/10.4204/EPTCS.407.8), *EPTCS* 407 (NCMA 2024), §6, pp. 113–114, proof of Theorem 2, especially the equivalence preceding Observations 1–3. The authors compare their simulation to P. Lincoln, J. Mitchell, A. Scedrov and N. Shankar, [“Decision problems for propositional linear logic”](https://doi.org/10.1016/0168-0072(92)90075-B), Lemma 3.4.
