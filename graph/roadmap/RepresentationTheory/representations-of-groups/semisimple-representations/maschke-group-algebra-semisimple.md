# Maschke's theorem: the group algebra is semisimple

Let $G$ be a finite group and $k$ an algebraically closed field whose characteristic does not
divide $|G|$. Let $k[G]$ be the group algebra: the $k$-vector space with basis
$\{a_g : g \in G\}$ and multiplication $a_g a_h = a_{gh}$. Then $k[G]$ is semisimple: its radical
is zero, that is, the only element of $k[G]$ that acts by $0$ in every irreducible representation
of $k[G]$ is $0$.

## Depends on

- [Simple module over a ring](../../../Algebra/modules/simple-module.md), for irreducible representations of $k[G]$, which are the simple $k[G]$-modules

## Proof depends on

- [Maschke's theorem: invariant complements](maschke-invariant-complement.md), with Webb, Corollary 1.2.5 and Proposition 6.3.2

## Remarks

The radical and semisimplicity used here are those of a finite-dimensional algebra (Webb,
Proposition 6.3.2). Mathlib proves that, when $k$ is any field in which the order of $G$
is nonzero, every submodule of a module over $k[G]$ has a complementary submodule
([invariant complements](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Maschke.lean#L162 "MonoidAlgebra.Submodule.exists_isCompl")).

For complex representations, see also [Maschke's theorem](../../finite-group-representations/maschke-s-theorem/maschke-decomposition.md).

## Sources

- P. Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), version of 23 February 2016, §1.1, pp. 4–5 (group algebra); §1.2, Theorem 1.2.1, pp. 6–7, and Corollary 1.2.5, p. 9; §2.1, p. 15 (regular module criterion); §6.3, Proposition 6.3.2(1), (3)(b), p. 91 (annihilation of simple modules and the zero-radical criterion).
- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, §1.2 and Example 1.6(5), p. 7; Definitions 2.9 and 2.15, pp. 26–27; Proposition 2.16; Theorem 3.1(i), p. 33. (not read; unverified)
