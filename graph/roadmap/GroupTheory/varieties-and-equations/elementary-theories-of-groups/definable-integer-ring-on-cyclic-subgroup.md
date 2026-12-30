# A definable integer ring on an infinite cyclic subgroup

Let $K,S,A,G,\Gamma$ satisfy the higher rank arithmetic hypotheses. There exists an element $\alpha\in\Gamma$ of infinite order such that its cyclic subgroup $C=\langle\alpha\rangle=\{\alpha^r:r\in\mathbb Z\}$ is first-order definable in $\Gamma$, and the graph of the map

$$
C\times C\longrightarrow C,\qquad (\alpha^r,\alpha^s)\longmapsto\alpha^{rs}
$$

is first-order definable in $\Gamma$. Both definitions are in the language of groups with parameters from $\Gamma$ allowed. With group multiplication as addition, the displayed map as multiplication, the group identity as zero, and $\alpha$ as one, $C$ is a copy of the integer ring under $\alpha^r\mapsto r$.

## Depends on

- [Higher rank arithmetic hypotheses of Avni and Meiri](higher-rank-arithmetic-hypotheses.md)
- [The first-order language of groups](../../../Logic/model-theory/first-order-language-of-groups/group-language.md)

## Proof depends on

- [A definable family containing the projective congruence subgroups](definable-family-of-congruence-subgroups.md)
- Avni and Meiri, Propositions 5.2 and 5.3, as used in §5.3 to obtain the definable subgroup and the finiteness bounds.
- Avni and Meiri, Claims 5.20 and 5.21: uniform coding of finite subsets of the center of the relevant centralizer.
- Robinson's definability of integer multiplication from addition and divisibility, with parameters, as invoked in §5.3.

## Expansion

In §5.3 the authors use the finite-subset codes to define membership in $\langle\beta\rangle$ uniformly for infinite-order elements $\beta$ in the chosen centralizer center. Taking $\beta=\alpha$ gives the domain $C$. For nonzero $r,s\in\mathbb Z$, the test $\alpha^s\in\langle\alpha^r\rangle$ expresses $r\mid s$. The cases with a zero exponent are settled by testing equality with the group identity: every integer divides zero, and zero divides only zero. Ambient group multiplication adds exponents, so Robinson's result supplies multiplication of exponents.

## Sources

- N. Avni and C. Meiri, “On the model theory of higher rank arithmetic groups,” *Duke Mathematical Journal* 172 (2023), no. 13, 2537–2590, https://doi.org/10.1215/00127094-2022-0105. See https://arxiv.org/pdf/2008.01793v2, Theorem 5.1, p. 25, and its proof in §5.3, pp. 35–37. The statement uses the hypotheses of Corollary 1.4, p. 2.
