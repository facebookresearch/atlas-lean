# The initial trace encodes a constrained trace equation

A marker-delimited trace encodes both a constrained trace equation and the ordered tuple of values of its variables.

Let $(U,V,\mu)$ be a [trace equation with recognizable constraints](trace-equations-with-constraints.md) with variables $\mathcal X=\{X_1,\ldots,X_k\}$ after [eliminating self-involuting constants](self-involuting-constants-can-be-eliminated-from-trace-equations.md). Thus $\#$ is the only self-involuting constant, $\rho(\#)=\mathcal R$, every other constant has a nonempty proper set of resources, and no variable value contains $\#$. Define

$$
W_{\mathrm{init}}=
\#X_1\#\cdots X_k\#U\#V\#\bar U\#\bar V\#
\bar X_k\#\cdots\bar X_1\#.
$$

For every constant-fixing morphism $\sigma$ that respects the involution and the constraints,

$$
\sigma(U)=\sigma(V)
\quad\Longleftrightarrow\quad
\sigma(W_{\mathrm{init}})=\overline{\sigma(W_{\mathrm{init}})}.
$$

The prefix $\#X_1\#\cdots X_k\#$ records the ordered tuple $(\sigma(X_1),\ldots,\sigma(X_k))$; the marker never commutes past another constant because every other constant has a nonempty resource set.

## Depends on

- [Trace equations with recognizable constraints](trace-equations-with-constraints.md)
- [Self-involuting constants can be eliminated from trace equations](self-involuting-constants-can-be-eliminated-from-trace-equations.md)

## Proof depends on

None.

## Sources

- Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016), https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 3 ("Basic concepts"), the paragraph defining $W_{\mathrm{init}}$; detailed verification in arXiv:1603.02966v1, https://arxiv.org/abs/1603.02966v1, Appendix A.4, Equations (3)--(5)
