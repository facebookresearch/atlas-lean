# The symmetric group is a semidirect product of the alternating group and a transposition

Let $n \ge 2$, let $S_n$ be the symmetric group on $\{1, \dots, n\}$ and $A_n$ its alternating subgroup, and let $\tau \in S_n$ be a transposition, a permutation that interchanges two elements and fixes all the others. Then $A_n$ is normal in $S_n$, $A_n \{1, \tau\} = S_n$ and $A_n \cap \{1, \tau\} = \{1\}$, so that $S_n$ is the semidirect product of its subgroups $A_n$ and $\{1, \tau\}$: the map $(\sigma, t) \mapsto \sigma t$ is an isomorphism

$$
A_n \rtimes_\varphi \{1, \tau\} \to S_n,
$$

where $\varphi\colon \{1, \tau\} \to \operatorname{Aut}(A_n)$ is conjugation, $\varphi(t)(\sigma) = t \sigma t^{-1}$.

## Depends on

- [Symmetric group: the group of permutations of a set](../../automorphisms/automorphism-groups/symmetric-group.md), for $S_n$
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md), for $A_n$
- [Subgroup](../../group-basics/subgroup.md), for the subgroup $\{1, \tau\}$
- [Normal subgroup](../../group-basics/normal-subgroup.md), for the normality of $A_n$
- [Semidirect product of groups](semidirect-product.md), for $A_n \rtimes_\varphi \{1, \tau\}$
- [Conjugation homomorphism from a group to its automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md), for conjugation in $S_n$, which restricts to $A_n$ by normality
- [Automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md), for the target of the restricted action on $A_n$
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the isomorphism onto $S_n$

## Proof depends on

- [A subgroup of index two is normal](../../group-basics/cosets-index-and-normality/index-two-subgroup-is-normal.md), since $A_n$ has index $2$ in $S_n$ and $\tau \notin A_n$
- [A group with a normal subgroup and a complement is a semidirect product](a-group-with-a-normal-subgroup-and-a-complement-is-a-semidirect-product.md), for the isomorphism $(\sigma, t) \mapsto \sigma t$

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Example 3.9(b), p. 47, for $\tau = (1\,2)$, with Definition 3.8, p. 46, and 1.19, p. 15, for transpositions.
- K. Conrad, *Semidirect products*, expository note, <https://kconrad.math.uconn.edu/blurbs/grouptheory/semidirect-product.pdf> (version dated 25 April 2026), Example 4.2, p. 7, for an arbitrary transposition $\tau$, using Theorem 4.1, p. 7.
