# A group of squarefree order is a semidirect product of two cyclic groups

Let $G$ be a finite group whose order is squarefree, that is, not divisible by the square of any prime (the trivial group included). Let $G'$ be the commutator subgroup of $G$. Then $G'$ and the quotient $G/G'$ are cyclic groups whose orders are squarefree and coprime, and there is a homomorphism $\varphi\colon G/G' \to \operatorname{Aut}(G')$ such that

$$
G \cong G' \rtimes_\varphi (G/G').
$$

In particular, $G$ is a semidirect product of two cyclic groups.

## Depends on

- [Prime number](../../../NumberTheory/primes-primality/prime-number.md), for the squarefree condition
- [Commutator subgroup of a group](../../commutators-and-engel-conditions/commutator-subgroup.md), for $G'$
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md), for $G/G'$
- [Abelianization of a group](../../commutators-and-engel-conditions/abelianization.md), for the quotient $G/G'$
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md), for the cyclic groups $G'$ and $G/G'$
- [Automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md), for $\operatorname{Aut}(G')$
- [Semidirect product of groups](semidirect-product.md), for $G' \rtimes_\varphi (G/G')$
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the isomorphism

## Proof depends on

- [Cauchy's theorem: a finite group whose order is divisible by a prime p has an element of order p](../../permutation-groups/symmetric-groups/cauchy-theorem-groups.md), for elements of prime order
- [The automorphism group of a cyclic group of order n is the unit group of Z/nZ](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphisms-of-a-cyclic-group.md)
- [A group with a normal subgroup and a complement is a semidirect product](a-group-with-a-normal-subgroup-and-a-complement-is-a-semidirect-product.md), for the final isomorphism

## Sources

- K. Conrad, *Semidirect products*, §10, p. 21; Theorem 10.2 and proof, Steps 3–4, pp. 22–23; Theorem 4.1, p. 7.
- O. Hölder, *Die Gruppen mit quadratfreier Ordnungszahl*, Nachrichten von der Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse (1895), 211–229, §4, pp. 215–218; §5, (4), p. 218.
- A. A. Alabdali and N. P. Byott, [*Hopf-Galois structures of squarefree degree*](https://arxiv.org/abs/1910.07811v2), §2, Lemma 2.1, pp. 2–3 (the squarefree case, including order one), and §4, opening paragraph, p. 5 (the derived group).
- M. Tărnăuceanu, [*The normal subgroup structure of ZM-groups*](https://arxiv.org/abs/1502.04776v1), Ann. Mat. Pura Appl. 193 (2014), 1085–1088; §1, p. 2 of the author’s version, for the presentation with cyclic derived group and cyclic quotient of coprime orders.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`IsZGroup.of_squarefree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/ZGroup.lean#L57 "IsZGroup.of_squarefree") and the [forward construction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/ZGroup.lean#L323-L328) in [`isZGroup_iff_exists_mulEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/ZGroup.lean#L320 "isZGroup_iff_exists_mulEquiv") (the chosen normal factor is the commutator subgroup and the complement is identified with the abelianization); [`Squarefree.squarefree_of_dvd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Squarefree/Basic.lean#L80 "Squarefree.squarefree_of_dvd") for the squarefreeness of divisors.
