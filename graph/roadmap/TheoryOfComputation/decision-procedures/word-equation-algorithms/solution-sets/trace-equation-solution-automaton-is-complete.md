# The trace-equation solution automaton is complete

Every solution of a linearly bounded extended trace equation is recovered by a path to a final state of the solution automaton.

There is a constant $\kappa''\ge 1$, depending on the resource set $\mathcal R$ but independent of the input size $n$, with the following property. Let $V$ be a state of the [trace-equation solution automaton](trace-equation-solution-automaton.md) whose state norm is at most $\kappa''n$. If $V$ has a solution $(\alpha,\sigma)$, then there is a path from $V$ to a final state, labelled by $h_1,\ldots,h_m$, such that

$$
\sigma=h_1h_2\cdots h_m.
$$

In particular, every solution of the initial constrained trace equation occurs among the tuples produced by accepting paths.

## Depends on

- [The trace-equation solution automaton](trace-equation-solution-automaton.md)

## Proof depends on

- [Trace-equation recompression keeps equations linear](trace-equation-recompression-keeps-equations-linear.md)

## Sources

- Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016), https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Lemma 9 in Section 4.4.4 ("Completeness")
- Volker Diekert, Artur Jeż, Manfred Kufleitner, Alexander Thumm, "Solutions of word equations over partially commutative structures", International Journal of Algebra and Computation (2026), https://doi.org/10.1142/S0218196726500402; read as arXiv:1603.02966v4, https://arxiv.org/abs/1603.02966v4, Corollary 131 and the proof of Theorem 21 in Section 15
