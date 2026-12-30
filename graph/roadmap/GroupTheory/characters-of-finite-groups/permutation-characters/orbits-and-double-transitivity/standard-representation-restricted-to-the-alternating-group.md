# Restriction of the standard representation to the alternating group

Let $n\ge 4$ be an integer. The symmetric group $S_n$ acts on $\mathbb C^n$ by $g\cdot e_i=e_{g(i)}$ on the standard basis. Suppose $\mathbb C^n\cong\mathbb C\oplus V$ as representations of $S_n$, with $\mathbb C$ trivial and $V$ simple. Then the restriction of $V$ to the alternating group $A_n$ is simple: $V$ is nonzero and its only subspaces invariant under every even permutation are $0$ and $V$.

## Depends on

- [Decomposition of the natural permutation representation of the symmetric group](natural-permutation-representation-of-the-symmetric-group.md)
- [Symmetric group: the group of permutations of a set](../../../automorphisms/automorphism-groups/symmetric-group.md)
- [Alternating group on a finite set](../../../permutation-groups/symmetric-groups/alternating-group.md)
- [Restriction of a group representation to a subgroup](../../../../RepresentationTheory/representations-of-groups/restriction-induction-and-coinduction-of-represe/clifford-theory/restriction-to-a-subgroup.md)
- [Simple module over a ring](../../../../Algebra/modules/simple-module.md), for the complex group algebras of $S_n$ and $A_n$.

## Proof depends on

- [Multiple transitivity of the alternating group](alternating-group-on-ordered-tuples.md), for the action of $A_n$ on ordered $(n-2)$-tuples of distinct letters.
- [Transitivity passes to shorter tuples](transitivity-passes-to-shorter-tuples.md), with $2\le n-2\le n$, for double transitivity on the $n$ letters.
- [Double transitivity and the deleted permutation character](double-transitivity-and-the-deleted-permutation-character.md), applied to the natural action of $A_n$.
- [Character criterion for irreducibility](../../../../RepresentationTheory/finite-group-representations/characters-of-representations/irreducible-iff-class-inner-product-self.md), for the restricted summand after taking traces in the decomposition on $A_n$.

## Sources

- P. Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s text of 23 February 2016, §5.2, Example 5.2.4, p. 78; the actions of the symmetric and alternating groups before Lemma 5.2.2, p. 77.
- For irreducibility of a representation: [`Representation.IsIrreducible`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Irreducible.lean#L28 "Representation.IsIrreducible"), mathlib4 at the pinned revision.
- For invariance under isomorphism and the trace on the two summands: the mathlib Community, *mathlib4*, [`Representation.char_iso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Character.lean#L72-L77 "Representation.char_iso") and [`LinearMap.trace_prodMap'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Trace.lean#L218-L223 "LinearMap.trace_prodMap'").
