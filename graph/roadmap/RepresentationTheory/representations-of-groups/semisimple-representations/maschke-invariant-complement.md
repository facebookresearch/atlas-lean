# Maschke's theorem: invariant complements

Let $G$ be a finite group and $k$ a field whose characteristic does not divide $|G|$, that is, the
order of $G$ is nonzero in $k$. Let $V$ be a module over the group algebra $k[G]$, and let
$W \subseteq V$ be a $k[G]$-[submodule](../../../Algebra/modules/submodule.md). Then there is a
$k[G]$-submodule $W' \subseteq V$ with $V = W \oplus W'$.

In the language of representations, let $V$ be a representation of $G$ over $k$, given by a group
homomorphism $\rho \colon G \to GL(V)$. It is a $k[G]$-module, and its $k[G]$-submodules are its
subrepresentations, that is, the subspaces $W \subseteq V$ with $\rho(g) W \subseteq W$ for every
$g \in G$. So every subrepresentation $W \subseteq V$ has a complementary subrepresentation
$W' \subseteq V$, with $V = W \oplus W'$.

## Remarks

Webb proves Theorem 1.2.1 by averaging over $G$ a projection of $V$ onto $W$.

The field need not be algebraically closed, and $V$ need not have finite dimension: the theorem
holds over every field in which the order of $G$ is nonzero.

## Sources

- P. Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), version of 23 February 2016, §1.1, Proposition 1.1.5 and the discussion following it, p. 5 (invariant subspaces); §1.2, Theorem 1.2.1 and its proof, pp. 6–7.
- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, §1.2, p. 7; Definition 1.11, p. 8; proof of Theorem 3.1, p. 33. (not read; unverified)
- The statement on this page is proved here in Mathlib: [MonoidAlgebra.Submodule.exists_isCompl](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Maschke.lean#L162 "MonoidAlgebra.Submodule.exists_isCompl").
