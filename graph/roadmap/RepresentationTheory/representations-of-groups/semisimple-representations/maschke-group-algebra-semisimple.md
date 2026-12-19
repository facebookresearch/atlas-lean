# Maschke's theorem: the group algebra is semisimple

Let $G$ be a finite group and $k$ an algebraically closed field whose characteristic does not
divide $|G|$. Let $k[G]$ be the group algebra: the $k$-vector space with basis
$\{a_g : g \in G\}$ and multiplication $a_g a_h = a_{gh}$. Then $k[G]$ is semisimple: its radical
is zero, that is, the only element of $k[G]$ that acts by $0$ in every irreducible representation
of $k[G]$ is $0$.

## Depends on

- [Simple module over a ring](../../../Algebra/modules/simple-module.md), for irreducible representations of $k[G]$, which are the simple $k[G]$-modules

## Proof depends on

- [Maschke's theorem: invariant complements](maschke-invariant-complement.md), with the source's Proposition 2.16

## Remarks

The radical and semisimplicity used here are those of a finite-dimensional algebra (the source's
Definitions 2.9 and 2.15). Mathlib proves that, when $k$ is any field in which the order of $G$
is nonzero, every submodule of a module over $k[G]$ has a complementary submodule
([invariant complements](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Maschke.lean#L162 "MonoidAlgebra.Submodule.exists_isCompl")).

For complex representations, see also [Maschke's theorem](../../finite-group-representations/maschke-s-theorem/maschke-decomposition.md).

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, <https://arxiv.org/abs/0901.0827v5>: Theorem 3.1 (i) (Maschke), p. 33, under the standing assumption of §1.2 (p. 7) that $k$ is algebraically closed; the radical, Definition 2.9, p. 26, and semisimple algebras, Definition 2.15, p. 27; the group algebra, Example 1.6 (5), p. 7. Published as Student Mathematical Library 59, American Mathematical Society, 2011; numbering and pages here are those of the arXiv version. (not read; unverified)
