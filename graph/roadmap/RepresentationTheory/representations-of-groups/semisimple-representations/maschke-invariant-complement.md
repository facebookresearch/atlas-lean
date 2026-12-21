# Maschke's theorem: invariant complements

Let $G$ be a finite group and $k$ an algebraically closed field whose characteristic does not
divide $|G|$. Let $V$ be a finite-dimensional representation of $G$ over $k$, given by a group
homomorphism $\rho \colon G \to GL(V)$, and let $W \subseteq V$ be a subrepresentation, that is, a
subspace with $\rho(g) W \subseteq W$ for every $g \in G$. Then there is a subrepresentation
$W' \subseteq V$ with $V = W \oplus W'$.

## Depends on

- [Submodule](../../../Algebra/modules/submodule.md), for subspaces of $V$; the $G$-invariant ones are exactly the submodules over the group algebra $k[G]$

## Remarks

Webb proves Theorem 1.2.1 by averaging over $G$ a projection of $V$ onto $W$.

Mathlib proves the form for any field $k$ in which the order of the group $G$ is nonzero, and any
module over $k[G]$, of finite dimension or not: every $k[G]$-submodule has a complementary
$k[G]$-submodule
([invariant complements](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Maschke.lean#L162 "MonoidAlgebra.Submodule.exists_isCompl")).

## Sources

- P. Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), version of 23 February 2016, §1.1, Proposition 1.1.5 and the discussion following it, p. 5 (invariant subspaces); §1.2, Theorem 1.2.1 and its proof, pp. 6–7.
- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, §1.2, p. 7; Definition 1.11, p. 8; proof of Theorem 3.1, p. 33. (not read; unverified)
