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
- [The automorphism group of a cyclic group of order n is the unit group of Z/nZ](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphisms-of-a-cyclic-group.md), for Step 3 of Conrad's proof
- [A group with a normal subgroup and a complement is a semidirect product](a-group-with-a-normal-subgroup-and-a-complement-is-a-semidirect-product.md), for the final isomorphism

## Sources

- K. Conrad, [*Semidirect products*](https://kconrad.math.uconn.edu/blurbs/grouptheory/semidirect-product.pdf), §10, p. 21 (squarefree includes one); Theorem 10.2 and its proof, pp. 22–23, especially Step 4 (the commutator subgroup, abelianization, coprime squarefree orders and splitting); Theorem 4.1, p. 7 (the action).
- O. Hölder, *Die Gruppen mit quadratfreier Ordnungszahl*, Nachrichten von der Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse (1895), 211–229, §4, pp. 215–218, and §5, relations (4) on [p. 218](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN252457811_1895:00000230/full/1300,/0/default.jpg), for the decomposition into two cyclic groups, not the identification of the normal factor with the commutator subgroup.
