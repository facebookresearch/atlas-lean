# Maschke's theorem: invariant complements

Let $G$ be a finite group and $k$ an algebraically closed field whose characteristic does not
divide $|G|$. Let $V$ be a finite-dimensional representation of $G$ over $k$, given by a group
homomorphism $\rho \colon G \to GL(V)$, and let $W \subseteq V$ be a subrepresentation, that is, a
subspace with $\rho(g) W \subseteq W$ for every $g \in G$. Then there is a subrepresentation
$W' \subseteq V$ with $V = W \oplus W'$.

## Depends on

- [Submodule](../../../Algebra/modules/submodule.md), for subspaces and subrepresentations, which are the $k[G]$-submodules

## Remarks

The source proves this inside its proof of Maschke's theorem, by averaging over $G$ a projection
of $V$ onto $W$.

Mathlib proves the form for any field $k$ in which the order of the group $G$ is nonzero, and any
module over $k[G]$, of finite dimension or not: every $k[G]$-submodule has a complementary
$k[G]$-submodule
([invariant complements](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Maschke.lean#L162 "MonoidAlgebra.Submodule.exists_isCompl")).

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, <https://arxiv.org/abs/0901.0827v5>: proof of Theorem 3.1 (Maschke), p. 33, under the standing assumption of §1.2 (p. 7) that $k$ is algebraically closed; subrepresentations, Definition 1.11, p. 8. Published as Student Mathematical Library 59, American Mathematical Society, 2011; numbering and pages here are those of the arXiv version. (not read; unverified)
