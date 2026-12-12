# Decomposition of the natural permutation representation of the symmetric group

For $n\ge 2$, let $S_n$ act on $\mathbb C^n$ by permuting the vectors of the standard basis. This representation is the direct sum of the trivial line $\mathbb C(1,\ldots,1)$ and the irreducible $(n-1)$-dimensional representation on

$$
U_n=\{(z_1,\ldots,z_n)\in\mathbb C^n:z_1+\cdots+z_n=0\}.
$$

In character notation, if $\pi_n$ denotes the permutation character of $S_n$ on $\{1,\ldots,n\}$, $1_{S_n}$ the trivial character of $S_n$ and $\chi_{U_n}$ the character of the representation on $U_n$, then $\pi_n=1_{S_n}+\chi_{U_n}$.

## Depends on

- [Symmetric group: the group of permutations of a set](../../../automorphisms/automorphism-groups/symmetric-group.md)
- [Action of a group on functions on a permutation set](../../../../RepresentationTheory/finite-group-representations/loewy-series-of-permutation-modules/perm-act.md)
- [The trivial irreducible class](../../burnside-s-p-a-q-b-theorem/triv.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [A permutation character counts fixed points](permutation-character-counts-fixed-points.md)
- [Character of the trivial representation](../../burnside-s-p-a-q-b-theorem/char-fun-triv.md)
- [Character of a representation](../../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)

## Proof depends on

- [The constant line and its augmentation complement](constant-line-and-augmentation-subspace.md)
- [Double transitivity and the deleted permutation character](double-transitivity-and-the-deleted-permutation-character.md)

## Expansion

Prerequisite to attach: double transitivity of the natural action of $S_n$ for $n\ge 2$ (Chua, §7, first example on p. 34).

## Sources

- P. Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s text of 23 February 2016, §5.2, Example 5.2.4, p. 78.
- A. Singh, *Representation Theory of Finite Groups*, arXiv:1001.0462v2, Example 2.8, p. 12; Example 2.16, p. 14; Example 12.10, p. 59.
- D. Chua, [*Part II — Representation Theory*](https://dec41.user.srcf.net/notes/II_L/representation_theory.pdf), Lent 2016, notes based on lectures by S. Martin, §7, lemma on the trivial subspace and its zero-sum complement, p. 32, and symmetric-group example immediately after the double-transitivity criterion, p. 34.
- For irreducibility of a representation: [`Representation.IsIrreducible`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Irreducible.lean#L28 "Representation.IsIrreducible"), mathlib4 at the pinned revision.
