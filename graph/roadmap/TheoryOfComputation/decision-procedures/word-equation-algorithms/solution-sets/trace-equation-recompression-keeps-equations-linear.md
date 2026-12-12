# Trace-equation recompression keeps equations linear

For a fixed number of resources, every equation encountered by the trace-equation recompression algorithm has length linear in the input size.

Let $n$ be the input size of a constrained trace equation and treat $|\mathcal R|$ as constant. During every nondeterministic execution of the on-the-fly algorithm $\mathrm{TrEqSat}$ underlying the [trace-equation solution automaton](trace-equation-solution-automaton.md), there are $O(n)$ occurrences of variables and the current trace equation has length $O(n)$. The constants hidden in the bounds depend on $\mathcal R$ but not on $n$ or on the nondeterministic choices.

## Depends on

- [The trace-equation solution automaton](trace-equation-solution-automaton.md)

## Proof depends on

None.

## Sources

- Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016), https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Lemmas 7 and 8 in Section 4.4.1 ("Space usage")
- Volker Diekert, Artur Jeż, Manfred Kufleitner, Alexander Thumm, "Solutions of word equations over partially commutative structures", International Journal of Algebra and Computation (2026), https://doi.org/10.1142/S0218196726500402; read as arXiv:1603.02966v4, https://arxiv.org/abs/1603.02966v4, Corollary 131 and Equation (93) in Section 15
