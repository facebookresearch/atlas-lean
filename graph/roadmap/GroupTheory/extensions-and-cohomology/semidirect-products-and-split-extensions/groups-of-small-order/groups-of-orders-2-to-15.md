# The groups of orders 2 to 15

Let $C_n$ denote a cyclic group of order $n$, $S_3$ the symmetric group of degree $3$, $A_4$ the alternating group of degree $4$, $D_n$ the dihedral group of order $2n$ and $Q$ the quaternion group. For each order $n$ with $2 \le n \le 15$, every group of order $n$ is isomorphic to exactly one group in the following list, and the groups listed for each order are pairwise nonisomorphic:

| order | abelian | nonabelian |
|---|---|---|
| $2, 3, 5, 7, 11, 13$ | $C_n$ | none |
| $4$ | $C_4$, $C_2 \times C_2$ | none |
| $6$ | $C_6$ | $S_3$ |
| $8$ | $C_8$, $C_2 \times C_4$, $C_2 \times C_2 \times C_2$ | $Q$, $D_4$ |
| $9$ | $C_9$, $C_3 \times C_3$ | none |
| $10$ | $C_{10}$ | $D_5$ |
| $12$ | $C_{12}$, $C_2 \times C_6$ | $C_2 \times S_3$, $A_4$, $C_3 \rtimes C_4$ |
| $14$ | $C_{14}$ | $D_7$ |
| $15$ | $C_{15}$ | none |

Here $C_3 \rtimes C_4$ is the semidirect product in which a generator $b$ of $C_4$ acts on $C_3 = \langle a \rangle$ by $a \mapsto a^2 = a^{-1}$, the group with presentation $\langle a, b \mid a^3 = b^4 = 1,\ bab^{-1} = a^2 \rangle$.

So there are $1$ group of each prime order $n \le 13$, $2$ groups of each of the orders $4$, $6$, $9$, $10$ and $14$, $5$ groups of each of the orders $8$ and $12$, and $1$ group of order $15$.

## Depends on

- [Cyclic group](../../../group-basics/cyclic-groups/cyclic-group.md), for $C_n$
- [Direct product of two groups](../../../group-basics/products-and-standard-examples/direct-product-of-groups.md), for the direct products
- [Symmetric group: the group of permutations of a set](../../../automorphisms/automorphism-groups/symmetric-group.md), for $S_3$
- [Alternating group on a finite set](../../../permutation-groups/symmetric-groups/alternating-group.md), for $A_4$
- [Dihedral group](../../../group-basics/standard-families-of-groups/dihedral-groups/dihedral-group.md), for $D_4$, $D_5$ and $D_7$
- [Quaternion group](quaternion-group.md), for $Q$
- [Semidirect product of groups](../semidirect-product.md), for $C_3 \rtimes C_4$
- [Group given by generators and relations](../../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md), for the presentation of $C_3 \rtimes C_4$
- [Abelian group](../../../group-basics/abelian-group.md), for the split into abelian and nonabelian groups
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the classification up to isomorphism

## Proof depends on

- [A group of prime order is cyclic](../../../group-basics/cyclic-groups/group-of-prime-order-is-cyclic.md), for the prime orders
- [A group of order p² is abelian for a prime p](../../../finite-p-groups/basic-structure-of-finite-p-groups/a-group-of-order-p-squared-is-abelian.md), for the orders $4$ and $9$
- [Invariant factor decomposition of finite abelian groups](../../../abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-direct-sum-invariant-factors-of-fi.md), for the abelian groups of each order
- [A group of order 2p is cyclic or dihedral](../../../sylow-and-hall-subgroups/applications-of-the-sylow-theorems/groups-of-order-twice-an-odd-prime.md), for the orders $6$, $10$ and $14$, with $D_3 \cong S_3$
- [A nonabelian group of order 8 is dihedral or quaternion](nonabelian-groups-of-order-8.md), for the order $8$
- [Classification of groups of order 12](../../../sylow-and-hall-subgroups/applications-of-the-sylow-theorems/groups-of-order-twelve.md), for the order $12$
- [A group of order pq with p not dividing q − 1 is cyclic](../../../sylow-and-hall-subgroups/applications-of-the-sylow-theorems/groups-of-order-pq-with-p-not-dividing-q-minus-one-are-cyclic.md), for the order $15$

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, the table of groups of small order and the sentence before it, p. 15, with Example 1.28, p. 18, for the prime orders and p. 13 for the notation $C_n$. The table writes the third nonabelian group of order $12$ as $C_4 \rtimes C_3$; the group meant is the group $C_3 \rtimes C_4$ of Example 3.11, p. 48, from which the presentation is taken.
