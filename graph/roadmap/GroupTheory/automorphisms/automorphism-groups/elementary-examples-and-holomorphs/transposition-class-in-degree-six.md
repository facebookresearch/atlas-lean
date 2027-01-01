# The two possible images of the transposition class in degree six

Let $S_6$ be the symmetric group on $\{1,2,3,4,5,6\}$. Write $T$ for the set of transpositions and $U$ for the set of products of three pairwise disjoint transpositions. Every automorphism $\varphi$ of $S_6$ maps $T$ onto one of these two classes:

$$
\varphi(T)=
\begin{cases}
T & \text{if }\varphi\text{ is inner},\\
U & \text{if }\varphi\text{ is outer}.
\end{cases}
$$

## Depends on

- [Symmetric group: the group of permutations of a set](../symmetric-group.md)
- [Transposition](../../../permutation-groups/symmetric-groups/cycles-and-transpositions/transposition.md)
- [Automorphism group](../../inner-automorphisms-and-characteristic-subgroups/automorphism-group.md)
- [Inner automorphisms](../../inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md)
- [Outer automorphism group](../../inner-automorphisms-and-characteristic-subgroups/outer-automorphism-group.md)

## Proof depends on

- [Two permutations of a finite set are conjugate if and only if they have the same cycle type](../../../permutation-groups/symmetric-groups/conjugate-permutations-have-same-cycle-type.md)
- [The order of a permutation is the least common multiple of its cycle lengths](../../../permutation-groups/symmetric-groups/cycles-and-transpositions/order-of-a-permutation-is-the-lcm-of-its-cycle-lengths.md)
- [Restriction on images of the transposition class](transposition-class-image-restriction.md)
- [Transposition-preserving automorphisms are inner](transposition-preserving-automorphisms.md)

## Sources

- [P. J. Cameron, *Notes on finite group theory* (October 2013), Proposition 2.2.1, p. 48, §2.2.5, pp. 52–53, and Exercise 2.9, p. 64][cameron2013finite], for conjugacy, inner automorphisms and the class exchange in the outer case, respectively.
- [J. McCammond, *The Exceptional Symmetry*, arXiv:1412.1855v1 (2014), §1, pp. 2–3, especially the opening paragraph and Lemmas 1–2, and §3, p. 6][mccammond2014exceptional], for the possible images of the transposition class and the exchange of edges and factors.
- [B. Howard, J. Millson, A. Snowden and R. Vakil, *A description of the outer automorphism of S₆, and the invariants of six points in projective space*, arXiv:0710.5916v1 (2007), introduction, p. 1, §1.2, p. 2, and §2.4, p. 7][howard2007outer], for uniqueness modulo inner automorphisms, the image of $(1\,2)$ in the triangle action and the exchange of pairs and synthemes.
- Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for preservation of element order by an isomorphism and of conjugacy by a homomorphism: [`MulEquiv.orderOf_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L360 "MulEquiv.orderOf_eq") and [`MonoidHom.map_isConj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Conj.lean#L62 "MonoidHom.map_isConj").

[cameron2013finite]: https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf
[mccammond2014exceptional]: https://arxiv.org/pdf/1412.1855v1
[howard2007outer]: https://arxiv.org/pdf/0710.5916v1
