# Zassenhaus butterfly lemma

Let $G$ be a group and let $A^*, A, B^*, B$ be subgroups of $G$ such that $A^*$ is normal in $A$ and $B^*$ is normal in $B$. Then:

1. $A^*(A \cap B^*)$ is a normal subgroup of $A^*(A \cap B)$;
2. $B^*(A^* \cap B)$ is a normal subgroup of $B^*(A \cap B)$;
3. there is an isomorphism

$$
A^*(A \cap B) / A^*(A \cap B^*) \;\cong\; B^*(A \cap B) / B^*(A^* \cap B).
$$

Proof sketch (Gardner, Lemma II.8.9): the sets $A^*(A \cap B)$ and $A^*(A \cap B^*)$ are subgroups because $A^*$ is normal in $A$, and similarly for $B$. Both quotients in 3 are isomorphic to $(A \cap B)/D$ with $D = (A^* \cap B)(A \cap B^*)$, a normal subgroup of $A \cap B$: the map $a c \mapsto cD$ for $a \in A^*$ and $c \in A \cap B$ is a well-defined surjective homomorphism $A^*(A \cap B) \to (A \cap B)/D$ with kernel $A^*(A \cap B^*)$, which gives parts 1 and 3 for the left side, and symmetrically for the right side.

## Depends on

- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the isomorphism in part 3

- [Normal subgroup](../../group-basics/normal-subgroup.md), for the normality hypotheses and conclusions
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md), for the quotients in 3
- [Subgroup](../../group-basics/subgroup.md), for the subgroups $A$, $A^*$, $B$, $B^*$

## Proof depends on

- [The product of a subgroup and a normal subgroup](../../group-basics/cosets-index-and-normality/product-with-normal-subgroup.md), for the subgroups $A^*(A \cap B)$ and $A^*(A \cap B^*)$, products with the normal subgroup $A^*$ of $A$
- [The kernel of a homomorphism from a group is a normal subgroup](../../group-basics/homomorphisms-and-isomorphism-theorems/kernel-is-normal.md), for the normality of the kernel $A^*(A \cap B^*)$ in part 1
- [First isomorphism theorem for groups](../../group-basics/first-isomorphism-groups.md), for the isomorphism of part 3 with $(A \cap B)/D$

## Sources

- R. Gardner, *Modern Algebra*, lecture slides for Section II.8, Normal and Subnormal Series: Proofs of Theorems (February 1, 2018), <http://faculty.etsu.edu/gardnerr/5410/Beamer-Proofs/Proofs-II-8.pdf>, numbered after Section II.8 of T. W. Hungerford, *Algebra*, Lemma II.8.9 (Zassenhaus' Lemma, the Butterfly Lemma).
