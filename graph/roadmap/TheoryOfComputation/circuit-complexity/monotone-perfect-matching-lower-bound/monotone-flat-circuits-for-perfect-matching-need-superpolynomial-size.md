# Monotone circuits for bipartite perfect matching need superpolynomial size

Every monotone circuit that decides whether a bipartite graph with $m$ vertices on each side has a perfect matching has $m^{\Omega(\log m)}$ gates (Razborov, 1985), although the problem is solvable in polynomial time.

For $m\ge1$ let $f_m$ be the [perfect matching function](perfect-matching-function-and-the-matching-lattice.md) of the $m^2$ variables $x_{i,j}$ ($1\le i,j\le m$), one for each edge of the complete bipartite graph $K_{m,m}$.

A circuit here is a [well-formed](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md) [monotone flat circuit](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md) on the $m^2$ inputs $x_{i,j}$ (taken in row-major order) that has [fan-in at most two](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-fan-in-le-two.md); it computes $f_m$ when, for every input, its last gate has the value of $f_m$ under the [evaluation of flat circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md).

**Theorem.** There is a constant $c>0$ such that, for all sufficiently large $m$, every such circuit computing $f_m$ has at least $m^{c\log m}$ gates other than input gates.

This is the theorem of [Razborov's lower bound for monotone circuits computing perfect matching](razborov-perfect-matching-lower-bound-for-monotone-circuits.md) read in the flat-circuit model; the step between the two models is the derived note on the [folder page](README.md).

## Depends on

- [The perfect matching function, the matching lattice and the random test graphs](perfect-matching-function-and-the-matching-lattice.md): the function $f_m$.
- [Monotone circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md): the circuit model.
- [Circuits of fan-in at most two](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-fan-in-le-two.md): the fan-in restriction of the theorem.
- [Well-formed flat circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md): gates refer only to earlier gates.
- [Evaluation of a flat Boolean circuit](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md): the gate values, and the last gate as output.

## Proof depends on

- [Razborov's lower bound for monotone circuits computing perfect matching](razborov-perfect-matching-lower-bound-for-monotone-circuits.md)

## Sources

- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Algorithms and Combinatorics 27, Springer (2012), doi:10.1007/978-3-642-24508-4. Chapter 9 (Monotone circuits), §9.10 (Razborov's method of approximations, Theorem 9.30, Lemmas 9.31–9.32) and §9.11 (A lower bound for perfect matching, Lemmas 9.33–9.37 and Theorem 9.38 with proof), pp. 274–282; author copy of the chapter [https://web.vu.lt/mif/s.jukna/boolean/Chapter9.pdf](https://web.vu.lt/mif/s.jukna/boolean/Chapter9.pdf).
- A. A. Razborov, "Lower bounds on monotone complexity of the logical permanent", *Mathematical Notes of the Academy of Sciences of the USSR* 37(6) (1985), 485–493, doi:10.1007/BF01157687; Russian original *Matematicheskie Zametki* 37(6) (1985), 887–900. The original proof, cited by Jukna.
