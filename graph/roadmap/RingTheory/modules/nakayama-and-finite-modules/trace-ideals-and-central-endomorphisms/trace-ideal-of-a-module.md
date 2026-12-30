# Trace ideal of a module

Let $R$ be a commutative ring with identity and $M$ an $R$-module. The **trace ideal** of $M$ is

$$
\operatorname{tr}_R(M)=\sum_{\varphi\in\operatorname{Hom}_R(M,R)}\varphi(M),
$$

the set of the finite sums $\sum_l\varphi_l(m_l)$ with $\varphi_l\in\operatorname{Hom}_R(M,R)$ and $m_l\in M$. Each image $\varphi(M)$ is an ideal of $R$, so $\operatorname{tr}_R(M)$ is the smallest ideal that contains the values of all linear functionals on $M$.

- If there is a surjective $R$-linear map $M\to N$, then $\operatorname{tr}_R(N)\subseteq\operatorname{tr}_R(M)$. In particular isomorphic modules have the same trace ideal.
- For every family $(M_i)_{i\in I}$ of $R$-modules $\operatorname{tr}_R\bigl(\bigoplus_iM_i\bigr)=\sum_i\operatorname{tr}_R(M_i)$.
- $\operatorname{tr}_R(R)=R$, so the trace ideal of a free module with a nonempty basis is $R$. The trace ideal of the zero module is $0$.

The word trace refers to an ideal that belongs to a module, not to the trace of an endomorphism.

## Depends on

- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Range of a linear map as a subspace of its target](../../../../Algebra/modules/range-linear-map.md), in its form for modules

## Proof depends on

- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md), for the third statement; the first two compose functionals with the given map, with the inclusions and with the projections

## Expansion

Compare the definition with the cited article, and look for the three statements in it.

## Sources

- Abolfazl Tarizadeh, *Some results on pure ideals and trace ideals of projective modules*, *Acta Mathematica Vietnamica* **47** (2022), no. 2, 475–481, <https://doi.org/10.1007/s40306-021-00451-0>; in arXiv:2002.10139v2, p. 6, for the definition.
- The proofs of the three statements are derived here.
