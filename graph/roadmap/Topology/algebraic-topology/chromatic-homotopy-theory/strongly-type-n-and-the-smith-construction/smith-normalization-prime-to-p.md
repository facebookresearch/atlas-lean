# The normalization factor for Smith's Young symmetrizer is prime to $p$

Let $p$ be a prime and $m$ a positive integer. Take the [partition](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/young-diagrams-and-tableaux.md) $\lambda$ of $k=(p-1)\binom{m+1}{2}$ with row lengths

$$
\lambda_i=(p-1)(m+1-i)\qquad (1\le i\le m).
$$

Fill its diagram with $1,\ldots,k$ in order along the rows, starting at the top. Let $\Sigma_R$ and $\Sigma_C$ be the [row and column subgroups](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/row-and-column-subgroups.md) of the [symmetric group](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md) $\Sigma_k$ for this tableau. In the integral [group algebra](../../../../RepresentationTheory/representations-of-groups/modular-representations-of-finite-groups/group-algebra-of-a-finite-group.md) form the element

$$
\widetilde e=\sum_{r\in\Sigma_R}\sum_{c\in\Sigma_C}\operatorname{sgn}(c)\,rc\in\mathbb Z[\Sigma_k],
$$

where $\operatorname{sgn}(c)$ is the [sign of the permutation](../../../../GroupTheory/permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-permutation.md) $c$. The integer $\mu$ determined by $\widetilde e^2=\mu\widetilde e$ satisfies $p\nmid\mu$.

## Depends on

- [Partitions, Young diagrams and Young tableaux](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/young-diagrams-and-tableaux.md)
- [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Row and column subgroups of a Young tableau](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/row-and-column-subgroups.md)
- [Group algebra of a finite group](../../../../RepresentationTheory/representations-of-groups/modular-representations-of-finite-groups/group-algebra-of-a-finite-group.md)
- [Sign of a permutation of a finite set](../../../../GroupTheory/permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-permutation.md)

## Proof depends on

- [Young projectors](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/young-projectors.md)
- [Specht module $V_\lambda$](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/specht-module.md)
- [The product of the Young projectors is proportional to an idempotent](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/young-symmetrizer-quasi-idempotent.md)
- [Dimension of $V_\lambda$ from the Frobenius character formula](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/dimension-formula.md)

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Annals of Mathematics Studies 128, Princeton University Press, 1992, §C.1, p. 192 (normalization), Theorem C.1.3 and Lemma C.1.4 with its proof, pp. 193–194. Page numbers refer to the author's PDF created 2026-11-17 (SHA-256 `0879fb4f1521db1780df1b1a52667ca942cdc76468b2ba5697c773f92ed639d5`).
