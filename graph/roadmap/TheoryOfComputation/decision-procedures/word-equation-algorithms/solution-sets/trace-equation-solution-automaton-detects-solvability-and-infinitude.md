# The trace-equation solution automaton detects solvability and infinitude

The trim solution automaton is nonempty exactly when the constrained trace equation is solvable, and it has a directed cycle exactly when the equation has infinitely many solutions.

Let $\mathcal A$ be the [trim trace-equation solution automaton](trace-equation-solution-automaton.md). Then the input equation has a solution if and only if $\mathcal A$ has an accepting path. It has infinitely many distinct solution tuples if and only if $\mathcal A$ contains a directed cycle.

## Depends on

- [The trace-equation solution automaton](trace-equation-solution-automaton.md)

## Proof depends on

- [The trace-equation solution automaton is sound](trace-equation-solution-automaton-is-sound.md)
- [The trace-equation solution automaton is complete](trace-equation-solution-automaton-is-complete.md)

## Expansion

The journal proof uses trimness in both directions. Infinitely many solutions of unbounded length force a repeated state on accepting paths in the finite automaton. Conversely, let a cycle at a state $E$ have label $h$. Trimness supplies an access path to $E$ and a path from $E$ to a final state. Every $h(c)$ is nonempty, and a nontrivial compression on the cycle either lengthens some constant occurring in the state's equation or strictly changes its resource set. Replacing the cycle by its $2^{|\mathcal R|}$-fold repetition rules out a resource-only change, so some occurring constant satisfies $|h(c)|\ge 2$. Repeating the cycle then produces accepted solutions of strictly increasing length. Thus merely observing a weight-decreasing compression is not enough; the access and coaccess paths and the repeated-cycle argument are essential.

## Sources

- Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016), https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Theorem 1 and the final paragraph of Section 4.1
- Volker Diekert, Artur Jeż, Manfred Kufleitner, Alexander Thumm, "Solutions of word equations over partially commutative structures", International Journal of Algebra and Computation (2026), https://doi.org/10.1142/S0218196726500402; read as arXiv:1603.02966v4, https://arxiv.org/abs/1603.02966v4, Theorem 21 and the final five paragraphs of Section 15
