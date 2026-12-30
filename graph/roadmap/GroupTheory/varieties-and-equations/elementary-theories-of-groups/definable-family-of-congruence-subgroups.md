# A definable family containing the projective congruence subgroups

Let $K,S,A,G,\Gamma$ satisfy the higher rank arithmetic hypotheses. For a nonzero proper ideal $I$ of $A$, let $G(A;I)$ be the kernel of reduction $G(A)\to G(A/I)$. Let $G^*(A;I)$ be the inverse image of the center of $G(A)/G(A;I)$ under the quotient map, and put $\Gamma^*[I]=\Gamma\cap G^*(A;I)$.

There exist a positive integer $m$, a definable parameter set $Y\subseteq\Gamma^m$, and a single group formula $F(\bar y,x)$, with fixed parameters from $\Gamma$ allowed, such that for each $\bar y\in Y$ the fiber

$$
F_{\bar y}=\{x\in\Gamma:\Gamma\models F(\bar y,x)\}
$$

is a normal congruence subgroup of $\Gamma$, and for every nonzero proper ideal $I$ there is some $\bar y\in Y$ with $F_{\bar y}=\Gamma^*[I]$. The family may contain other normal congruence subgroups.

## Depends on

- [Higher rank arithmetic hypotheses of Avni and Meiri](higher-rank-arithmetic-hypotheses.md)
- [Center of a group](../../group-basics/group-center.md)
- [The first-order language of groups](../../../Logic/model-theory/first-order-language-of-groups/group-language.md)

## Proof depends on

- Avni and Meiri, Proposition 3.11: bounded products of conjugates and inverse conjugates that are dense in principal congruence subgroups for the congruence topology.
- Avni and Meiri, Proposition 4.3: a uniformly definable neighborhood basis at the identity for the projective congruence topology.

## Expansion

The proof of Theorem 4.2 combines the fixed product bound of Proposition 3.11 with the definable neighborhoods of Proposition 4.3. It takes normal subgroups given by products of that bounded length followed by a member of the neighborhood family. The bound fixes the number of parameters, independent of the ideal whose projective congruence subgroup is represented.

## Sources

- N. Avni and C. Meiri, “On the model theory of higher rank arithmetic groups,” *Duke Mathematical Journal* 172 (2023), no. 13, 2537–2590, https://doi.org/10.1215/00127094-2022-0105. See https://arxiv.org/pdf/2008.01793v2, §2 item 3, p. 6, for uniform definability; Proposition 3.11, p. 10; and Definition 4.1, Theorem 4.2, and Proposition 4.3, p. 19. The statement here uses the nonzero proper ideal levels of Theorem 4.2.
