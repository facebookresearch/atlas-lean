# The nontrivial action of C_4 on C_3 and its semidirect product

Let $C_3$ and $C_4$ be [cyclic groups](../../group-basics/cyclic-groups/cyclic-group.md) of orders $3$ and $4$, respectively. There is exactly one nontrivial homomorphism $\theta:C_4\to\operatorname{Aut}(C_3)$ into the [automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md) of $C_3$, and it sends a generator of $C_4$ to inversion on $C_3$. Its [semidirect product](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md) $G=C_3\rtimes_\theta C_4$ is a [nonabelian group](../../group-basics/abelian-group.md) of order $12$. If $a$ and $b$ are generators of $C_3$ and $C_4$, respectively, then $G$ has the [presentation](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)

$$
\langle a,b\mid a^3=b^4=1,\;bab^{-1}=a^2\rangle.
$$

## Depends on

- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md)
- [Semidirect product of groups](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Abelian group](../../group-basics/abelian-group.md)
- [Group given by generators and relations](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md)

## Proof depends on

- [The automorphism group of a cyclic group of order n is the unit group of Z/nZ](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphisms-of-a-cyclic-group.md)

## Expansion

- Prove that $C_3\rtimes_\theta C_4$ is nonabelian (stated without proof in Milne, 2025, *Group Theory*, version 4.01, Example 3.11, p. 48).
- Prove that $C_3\rtimes_\theta C_4$ has the presentation $\langle a,b\mid a^3=b^4=1,\;bab^{-1}=a^2\rangle$ (stated without proof in Milne, 2025, *Group Theory*, version 4.01, Example 3.11, p. 48).

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Example 3.11, p. 48; Example 5.16, p. 83.
