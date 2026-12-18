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

## Expansion

The conference proof invokes the whole on-the-fly analysis: `FixedResources(S)` and `Remove(S)` for each resource set; the variable and equation-size bounds of Lemmas 7--8; the lexicographic solution weight $(\lVert\alpha,\sigma\rVert,\lVert V\rVert)$ and its strict decrease; the internal removal and expansion of useless or invisible constants; and the verification that each subprocedure is a finite composition of substitution and compression transitions. The journal version supplies the detailed analysis across Sections 13--15. In particular, Corollary 131 constructs the path to a semi-final state while bounding every intermediate equation by

$$
|W|\le 2^{|\mathcal R|^2+7|\mathcal R|}\,|W_{\mathrm{init}}|
$$

and the number of variables by an explicit factor exponential in $|\mathcal R|$. Because these bounds are proved for the generated path before the finite automaton's cutoff is imposed, choosing $\kappa'$ above them keeps the path that completeness requires. This page remains not ready until those subprocedures and the decreasing-weight argument are broken into proof prerequisites.

## Sources

- Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016), https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Sections 4.3--4.4 and Lemma 9 in Section 4.4.4 ("Completeness")
- Volker Diekert, Artur Jeż, Manfred Kufleitner, Alexander Thumm, "Solutions of word equations over partially commutative structures", International Journal of Algebra and Computation (2026), https://doi.org/10.1142/S0218196726500402; read as arXiv:1603.02966v4, https://arxiv.org/abs/1603.02966v4, Sections 13--15, especially Corollary 131 and the proof of Theorem 21
