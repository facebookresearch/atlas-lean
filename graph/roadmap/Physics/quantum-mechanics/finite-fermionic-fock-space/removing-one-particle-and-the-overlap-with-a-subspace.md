# Removing one particle and the overlap with a subspace

Let $\mathcal F_M$ be the [fermionic Fock space](fermionic-creation-and-annihilation-operators.md) of $M\ge1$ modes with the annihilation operators $a_1,\dots,a_M$, and let $K\subseteq\mathcal F_M$ be a linear subspace of dimension $d$. For every $x\in\mathcal F_M$

$$
\sum_{j=1}^M\bigl\|\operatorname{proj}_Ka_jx\bigr\|^2\le d\,\|x\|^2,
$$

where $\operatorname{proj}_K$ is the orthogonal projection onto $K$. The bound does not depend on the number of modes, and neither $K$ nor $x$ has to lie in a sector with a fixed number of particles.

## Depends on

- [Fermionic creation and annihilation operators](fermionic-creation-and-annihilation-operators.md)

## Proof depends on

- [Canonical anticommutation relations](canonical-anticommutation-relations.md), for the norm of the map $V$
- [Parseval’s identity for a Hilbert basis](../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md), applied in $K$ with an orthonormal basis, for the squared norm of the projection
- [The norm of the adjoint](../../../Analysis/operator-theory/bounded-operators/douglas-factorization-lemma/norm-adjoint.md), for $\|V^*\|=\|V\|$

## Expansion

Compare the bound with the overlap bound in the cited article.

## Sources

- M. Lemm, B. Nachtergaele, S. Warzel and A. Young, *Recursive spectral relations and the charge vs neutral gap in fractional quantum Hall systems*, Journal of Mathematical Physics 67 (2026), 011901, <https://doi.org/10.1063/5.0292975>, Lemma 2.3 in the numbering of arXiv:2507.18814v1 (not read; unverified): background.
The statement in this form and its proof are derived here.
