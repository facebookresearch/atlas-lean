# Every automorphism is induced by an inner automorphism of a semidirect product with an infinite cyclic group

Let $N$ be a group and $\alpha$ an automorphism of $N$. Let $C_\infty$ be an infinite cyclic group with generator $a$, let $\theta\colon C_\infty \to \operatorname{Aut}(N)$ be the homomorphism with $\theta(a) = \alpha$, and let $G = N \rtimes_\theta C_\infty$. Then the element $g = (1, a)$ of $G$ satisfies

$$
g\,(n, 1)\,g^{-1} = (\alpha(n), 1) \quad \text{for all } n \in N.
$$

Thus, when $N$ is identified with the normal subgroup $\{(n, 1) : n \in N\}$ of $G$, the automorphism $\alpha$ is the restriction to $N$ of the inner automorphism $x \mapsto g x g^{-1}$ of $G$.

## Depends on

- [Automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md), for $\alpha$ and $\operatorname{Aut}(N)$
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md), for the infinite cyclic group $C_\infty$
- [Semidirect product of groups](semidirect-product.md), for $N \rtimes_\theta C_\infty$ and the normal subgroup $\{(n, 1)\}$
- [Normal subgroup](../../group-basics/normal-subgroup.md), for the normal subgroup $\{(n, 1) : n \in N\}$
- [Conjugation homomorphism from a group to its automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md), for the inner automorphism $x \mapsto g x g^{-1}$

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, 3.16, p. 49.
