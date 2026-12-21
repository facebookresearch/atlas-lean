# Normal subgroups of the symmetric group of degree at least five

Let $n \ge 5$. The only [normal subgroups](../../group-basics/normal-subgroup.md) of the symmetric group $S_n$ are $\{1\}$, the [alternating group](alternating-group.md) $A_n$ and $S_n$.

The argument: if $N \trianglelefteq S_n$, then $N \cap A_n \trianglelefteq A_n$, so $N \cap A_n$ is $A_n$ or trivial by [the simplicity of $A_n$](simplicity-of-alternating-groups/alternating-group-simple.md). In the first case $A_n \subseteq N$ and $A_n$ has index $2$, so $N$ is $A_n$ or $S_n$. In the second case $N$ embeds in $S_n/A_n$, so $|N| \le 2$, and a normal subgroup of order $2$ would consist of $1$ and an element whose conjugacy class has one element, that is, a nonidentity central element; but [conjugacy classes of permutations are cycle types](conjugate-permutations-have-same-cycle-type.md), and for $n \ge 3$ no nonidentity cycle type is a single permutation: conjugating a nonidentity permutation by a transposition that moves exactly one point of one of its nontrivial cycles gives a different permutation of the same cycle type (if $\sigma$ is an $n$-cycle $(a_1\, a_2 \cdots a_n)$, conjugate by $(a_1\, a_2)$ instead: for $n \ge 3$ the result sends $a_2$ to $a_1$, while $\sigma$ sends it to $a_3$).

## Depends on

- [Symmetric group: the group of permutations of a set](../../automorphisms/automorphism-groups/symmetric-group.md)
- [Alternating group on a finite set](alternating-group.md)
- [Normal subgroup](../../group-basics/normal-subgroup.md)

## Proof depends on

- [The alternating group on a finite set with at least five elements is simple](simplicity-of-alternating-groups/alternating-group-simple.md)
- [The alternating group of a finite set with at least two elements has index two in the symmetric group](order-of-alternating-group.md)
- [Two permutations of a finite set are conjugate if and only if they have the same cycle type](conjugate-permutations-have-same-cycle-type.md)
- [Second isomorphism theorem for groups](../../group-basics/homomorphisms-and-isomorphism-theorems/second-isomorphism-theorem.md)
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md)

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, Corollary 4.37.
