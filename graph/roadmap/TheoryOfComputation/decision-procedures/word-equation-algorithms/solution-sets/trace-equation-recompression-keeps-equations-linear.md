# Trace-equation recompression keeps equations linear

For a fixed number of resources, every state reached from the initial state along a path of the trace-equation solution automaton has linearly many variable occurrences and a trace equation of linear length.

Let $n$ be the input size of a constrained trace equation and treat $|\mathcal R|$ as constant. Along every path of substitution and compression transitions generated from the initial state of the [trace-equation solution automaton](trace-equation-solution-automaton.md), the current equation $W$ has $O(n)$ occurrences of variables and length $|W|=O(n)$. The constants hidden in the bounds depend on $\mathcal R$ but not on $n$ or on the nondeterministic path.

## Depends on

- [The trace-equation solution automaton](trace-equation-solution-automaton.md)

## Proof depends on

None.

## Expansion

This page still packages the analysis of several subprocedures. A ready expansion must separately account for `FixedResources(S)`, including uncrossing and compressing blocks, quasi-blocks and pairs; `Remove(S)`, including splitting variables and lifting arcs; and `TrEqSat`, which applies `FixedResources(S)` and then `Remove(S)` in resource order. It must then isolate the recurrence bounding variable creation (Lemma 7) and the amortized compression estimate bounding equation length (Lemma 8). The journal version combines the corresponding path and size bounds in Corollary 131, with explicit constants exponential in $|\mathcal R|$.

## Sources

- Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016), https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Sections 4.3.1--4.3.3 for `FixedResources(S)`, `Remove(S)` and `TrEqSat`, and Lemmas 7--8 in Section 4.4.1 for the bounds
- Volker Diekert, Artur Jeż, Manfred Kufleitner, Alexander Thumm, "Solutions of word equations over partially commutative structures", International Journal of Algebra and Computation (2026), https://doi.org/10.1142/S0218196726500402; read as arXiv:1603.02966v4, https://arxiv.org/abs/1603.02966v4, Corollary 131 and Equation (93) in Section 15
