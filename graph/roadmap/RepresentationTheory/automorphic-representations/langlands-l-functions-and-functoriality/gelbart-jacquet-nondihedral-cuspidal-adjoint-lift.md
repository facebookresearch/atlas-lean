# Cuspidal adjoint lift in the absence of nontrivial self-twists

Let $K$ be a number field, write $\mathbb{A}_K$ for its adele ring, and let $\sigma=\bigotimes'_v\sigma_v$ be a unitary irreducible [cuspidal automorphic representation](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md) of $\mathrm{GL}_2(\mathbb{A}_K)$. Assume that $\sigma\otimes\chi\not\cong\sigma$ for every nontrivial character $\chi$ of $K^\times\backslash\mathbb{A}_K^\times$.

There exists a cuspidal automorphic representation $A=\bigotimes'_vA_v$ of $\mathrm{GL}_3(\mathbb{A}_K)$ such that $A_v$ is a [local adjoint lift](gelbart-jacquet-local-adjoint-lift.md) of $\sigma_v$ at every place $v$.

## Depends on

- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md)
- [Local adjoint lift and its defining factors](gelbart-jacquet-local-adjoint-lift.md)

## Proof depends on

- [Local adjoint lift and its defining factors](gelbart-jacquet-local-adjoint-lift.md)
- [Meromorphic continuation and functional equation of twisted adjoint L-functions](gelbart-jacquet-twisted-adjoint-functional-equation.md)

## Expansion

- Prove that $\sigma_v$ admits a local adjoint lift at every finite place $v$ (Gelbart and Jacquet, 1978, Theorem 9.3(2))
- Define $S$ as the finite set of finite places $v$ where $\sigma_v$ is not a quasicharacter twist of an unramified representation (Gelbart and Jacquet, 1978, §8)
- Prove that $L_2(s,\sigma,\chi)$ is entire when $\chi_v$ is sufficiently ramified for every $v\in S$ and $\chi$ is ramified at at least one finite place (Gelbart and Jacquet, 1978, Theorem 8.1)
- Prove that $L_2(s,\sigma,\chi)$ is bounded in vertical strips of finite width for the same characters $\chi$ (Gelbart and Jacquet, 1978, Theorem 8.1)
- Define $T$ by $T=S$ if $S\ne\varnothing$ and $T=\{w\}$ otherwise, where $w$ is any finite place (Gelbart and Jacquet, 1978, §9.5)
- Prove that $L(s,A_v\otimes\chi_v)=1$ for $v\in T$ when $\chi_v$ is sufficiently ramified, where $A_v$ is the local adjoint lift of $\sigma_v$ (used without proof in Gelbart and Jacquet, 1978, §9.5, citing [JPSS], §5.1)
- Prove that $\varepsilon(s,A_v\otimes\chi_v;\psi_v)=\varepsilon(s,\chi_v;\psi_v)^3$ for $v\in T$ when $\chi_v$ is sufficiently ramified and $\psi_v$ is a nontrivial additive character of $K_v$ (used without proof in Gelbart and Jacquet, 1978, §9.5, citing [JPSS], §5.1)
- Prove that the character-twist data constructed from $\sigma$ give a realization by slowly increasing smooth functions on $\mathrm{GL}_3(K)Z_3(\mathbb{A}_K)\backslash\mathrm{GL}_3(\mathbb{A}_K)$, where $Z_3$ is the center of $\mathrm{GL}_3$ (used without proof in Gelbart and Jacquet, 1978, §9.2, citing Jacquet, Piatetski-Shapiro and Shalika, Automorphic forms on GL(3), §13)
- Prove that the representations produced at the finite places where local lifting has not yet been established satisfy the defining local adjoint factor identities for every quasicharacter (not covered in Gelbart and Jacquet, 1978, §9.4)
- Prove that the converse-theorem realization associated with $\sigma$ can only be the cuspidal alternative (stated without proof in Gelbart and Jacquet, 1978, §9.8)
- Prove that comparison of the global functional equations identifies the prescribed local adjoint lift with the local component of the cuspidal representation at every place in $T$ (Gelbart and Jacquet, 1978, §9.8)

## Remarks

This page is not_ready because the supplied passages do not complete the local factor comparison begun in §9.4 or provide the exclusion of the noncuspidal converse-theorem alternatives invoked in §9.8.

## Sources

S. Gelbart and H. Jacquet, A relation between automorphic representations of GL(2) and GL(3), Ann. Sci. École Norm. Sup. (4) 11, 471–542, 1978, [Numdam](https://www.numdam.org/item/ASENS_1978_4_11_4_471_0/): Theorem 8.1, §§9.1–9.2, Theorem 9.3(2)–(3), §§9.4–9.5, §9.8.
