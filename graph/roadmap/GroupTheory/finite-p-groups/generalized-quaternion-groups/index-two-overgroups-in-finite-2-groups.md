# Index-two overgroups in finite two-groups

Let $r\ge 0$ be an integer and let $G$ be a group with $2^r$ elements. For every proper subgroup $H<G$, there is a subgroup $M$ with $H\le M<G$ and an element $g\in G\setminus M$ such that $G$ is the disjoint union of $M$ and $gM=\{gm:m\in M\}$. Thus $M$ has exactly two left cosets in $G$. For $r=0$ there is no proper subgroup, so the statement is vacuous.

## Depends on

- [Subgroup](../../group-basics/subgroup.md)

## Proof depends on

- [The conjugates of a subgroup correspond to the cosets of its normalizer](../../conjugacy-classes/conjugation-and-the-class-equation/number-of-conjugates-of-a-subgroup.md)

## Remarks

Choose a maximal proper subgroup $M$ containing $H$; one exists because $G$ is finite. Every left coset of $M$ has $|M|$ elements by translation, and two cosets that meet are equal: $am=bm'$ with $m,m'\in M$ implies $b^{-1}a=m'm^{-1}\in M$. The cosets therefore partition $G$ into equally sized sets. Since $|G|=2^r$ and $M$ is proper, their number is even and $|M|$ is also a power of two.

Write $N_G(K)=\{a\in G:aKa^{-1}=K\}$ for the normalizer of a subgroup $K\le G$. The normalizer is a subgroup by closure under products and inverses. If $N_G(M)\ne G$, maximality forces $N_G(M)=M$. Then the number of conjugates of $M$ in $G$ is the number of left cosets of $M$, which is even. Partition the conjugates into classes under conjugation by elements of $M$. For a conjugate $K$, the class of $K$ has size dividing $|M|$: two elements of $M$ give the same conjugate of $K$ exactly when they belong to the same left coset of $M\cap N_G(K)$ in $M$. So each class has size one or even size. A singleton class means $M\le N_G(K)$; but for $K=aMa^{-1}$ we have $N_G(K)=aN_G(M)a^{-1}=K$ under the assumption. Hence $M\le K$ and $|M|=|K|$, so $K=M$. There is exactly one singleton class, contradicting that the number of conjugates is even. Therefore $N_G(M)=G$.

Since every element of $G$ normalizes $M$, taking inverses of the elements in a left coset $aM$ gives the left coset $a^{-1}M$. This operation pairs the cosets not fixed by inversion. There are evenly many cosets, and $M$ is fixed, so another coset $gM\ne M$ is fixed as well. Then $g^{-1}M=gM$, so $g^2\in M$. Because $g$ normalizes $M$ and $g^2\in M$, the union $M\cup gM$ is closed under products and inverses. It is a subgroup strictly containing $M$, so maximality makes it all of $G$.

## Sources

- Keith Conrad, [*Generalized quaternions*](https://kconrad.math.uconn.edu/blurbs/grouptheory/genquat.pdf), undated expository notes, §4, proof of Corollary 4.6, p. 6. The proof invokes the index-two containment for finite two-groups; the argument above supplies that step.
