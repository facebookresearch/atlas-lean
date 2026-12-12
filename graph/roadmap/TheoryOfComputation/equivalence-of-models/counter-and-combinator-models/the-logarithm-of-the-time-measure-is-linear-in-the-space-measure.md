# The logarithm of the time measure is linear in the space measure

For closed terms of [the weak call-by-value λ-calculus $\mathsf{L}$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md) that have
a normal form and take at least one β-step to reach it,

$$\log \lVert s \rVert_T \in O(\lVert s \rVert_S),$$

that is, there is a constant $c$, not depending on $s$, with $\log_2 \lVert s \rVert_T \le c
\lVert s \rVert_S$ for every such term; the source's proof gives the explicit bound $\lVert s
\rVert_T \le 25^{\lVert s \rVert_S}$. Both measures are those of the calculus: $\lVert s
\rVert_T$ is the number of β-steps to the normal form and $\lVert s \rVert_S$ the size of the
largest term along that reduction.

The bound holds because reduction is deterministic, so no term repeats along the reduction,
and every term along it has size at most $\lVert s \rVert_S$, while the number of terms of
size at most $m$ grows only exponentially in $m$. A step counter for a run of $\lVert s
\rVert_T$ steps therefore fits, in binary, in space $O(\lVert s \rVert_S)$.

## Depends on

- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)

## Proof depends on

- [Programs: the compiled form of weak call-by-value terms](programs-the-compiled-form-of-weak-call-by-value-terms.md)

The source's count of the terms of a given size, through the injectivity of the compilation
$\gamma$ and the comparison of term size with program size, is internal to the source.

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Lemma 4.1 in Section 4.3, with its proof. In arXiv:1902.07515v1 this is Theorem 21,
  proved in Appendix C.
