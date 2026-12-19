# Restriction of the standard representation to the alternating group

Let $n\ge 4$, let $S_n$ act on $\mathbb C^n$ by permuting the vectors of the standard basis, and write $\mathbb C^n\cong\mathbb C\oplus V$ as a representation of $S_n$, with $\mathbb C$ trivial and $V$ simple. Then $V$ remains simple when restricted to $A_n$.

## Depends on

- [Decomposition of the natural permutation representation of the symmetric group](natural-permutation-representation-of-the-symmetric-group.md)
- [Symmetric group: the group of permutations of a set](../../../automorphisms/automorphism-groups/symmetric-group.md)
- [Alternating group on a finite set](../../../permutation-groups/symmetric-groups/alternating-group.md)

## Proof depends on

- [Double transitivity and the deleted permutation character](double-transitivity-and-the-deleted-permutation-character.md)

## Expansion

- Prove that for $n\ge4$ the natural action of the [alternating group](../../../permutation-groups/symmetric-groups/alternating-group.md) $A_n$ on $\{1,\dots,n\}$ is doubly transitive: for distinct $a_1,a_2$ and distinct $b_1,b_2$ some $\sigma\in A_n$ has $\sigma(a_1)=b_1$ and $\sigma(a_2)=b_2$ (stated without proof in Webb, §5.2, before Lemma 5.2.2, p. 77).

## Sources

- P. Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s text of 23 February 2016, §5.2, Example 5.2.4, p. 78; the actions of the symmetric and alternating groups before Lemma 5.2.2, p. 77.
- For irreducibility of a representation: [`Representation.IsIrreducible`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Irreducible.lean#L28 "Representation.IsIrreducible"), mathlib4 at the pinned revision.
