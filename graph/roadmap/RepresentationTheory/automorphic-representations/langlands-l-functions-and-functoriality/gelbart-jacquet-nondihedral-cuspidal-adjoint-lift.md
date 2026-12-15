# Cuspidal adjoint lift in the absence of nontrivial self-twists

Let $K$ be a number field, write $\mathbb A_K$ for its adele ring, and let $\sigma=\bigotimes'_v\sigma_v$ be a unitary irreducible [cuspidal automorphic representation](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md) of $\mathrm{GL}_2(\mathbb A_K)$. Assume that $\sigma\otimes\chi\not\cong\sigma$ for every nontrivial idele class character $\chi$ of $K$.

There exists a cuspidal automorphic representation $A=\bigotimes'_v A_v$ of $\mathrm{GL}_3(\mathbb A_K)$ such that $A_v$ is a [local adjoint lift](gelbart-jacquet-local-adjoint-lift.md) of $\sigma_v$ at every place $v$.

## Depends on

- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md)
- [Local adjoint lift and its defining factors](gelbart-jacquet-local-adjoint-lift.md)

## Proof depends on

- [Local adjoint lift and its defining factors](gelbart-jacquet-local-adjoint-lift.md)
- [Meromorphic continuation and functional equation of twisted adjoint L-functions](gelbart-jacquet-twisted-adjoint-functional-equation.md)
- [Tensor product theorem](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md)
- [Dihedral automorphic induction from quadratic extensions to GL₂](hecke-dihedral-automorphic-induction-gl2.md)

## Expansion

- Prove that $\sigma_v$ admits a local adjoint lift when $K_v$ is archimedean (Gelbart and Jacquet, 1978, Proposition 3.2)
- Prove that $\sigma_v$ admits a local adjoint lift at a finite place $v$ if $\sigma_v$ is not supercuspidal (not covered in Gelbart and Jacquet, 1978, Proposition 3.3(2))
- Prove that $\sigma_v$ admits a local adjoint lift at a finite place $v$ if $\sigma_v$ is supercuspidal and admits a nontrivial quadratic self-twist (not covered in Gelbart and Jacquet, 1978, Proposition 3.3(2))
- Prove that two local adjoint lifts of $\sigma_v$ at a finite place $v$ are equivalent (used without proof in Gelbart and Jacquet, 1978, Proposition 3.3(1), citing Jacquet, Piatetski-Shapiro and Shalika, Lemma 7.5.3)
- Prove that an unramified $\sigma_v$ with Satake parameter $\operatorname{diag}(\alpha_v,\beta_v)$ admits an unramified local adjoint lift with Satake parameter $\operatorname{diag}(\alpha_v/\beta_v,1,\beta_v/\alpha_v)$ (Gelbart and Jacquet, 1978, §3.5)
- Define $S$ as the finite set of finite places $v$ where $\sigma_v$ is not a quasicharacter twist of an unramified representation (Gelbart and Jacquet, 1978, §8)
- Define $T=S$ when $S\ne\varnothing$ and $T=\{w\}$ otherwise, where $w$ is a fixed finite place (Gelbart and Jacquet, 1978, §9.5)
- Define $\mathcal C_T$ as the family of idele class characters $\chi$ of $K$ with conductor exponent at least $n_v$ at every $v\in T$, where the integers $n_v\ge1$ are fixed large enough for local stability (not covered in Gelbart and Jacquet, 1978, §9.2)
- Prove that $L_2(s,\sigma,\chi)$ is entire for every $\chi\in\mathcal C_T$ (Gelbart and Jacquet, 1978, Theorem 8.1)
- Prove that $L_2(s,\sigma,\chi)$ is bounded in vertical strips of finite width for every $\chi\in\mathcal C_T$ (Gelbart and Jacquet, 1978, Theorem 8.1)
- Define $\mathcal D_\sigma=\{(L_2(s,\sigma,\chi),\varepsilon_2(s,\sigma,\chi),L_2(1-s,\sigma,\chi^{-1})): \chi\in\mathcal C_T\}$ as the character-twist input data (not covered in Gelbart and Jacquet, 1978, §9.2)
- Prove that there exists an automorphic representation $A'$ of $\mathrm{GL}_3(\mathbb A_K)$, cuspidal or induced from the parabolic subgroup with block sizes $(2,1)$, such that $L(s,A'\otimes\chi)=L_2(s,\sigma,\chi)$ for every $\chi\in\mathcal C_T$ (not covered in Gelbart and Jacquet, 1978, §9.2)
- Define $\mathcal V_\sigma$ as an automorphic realization of $A'$ with trivial central character by smooth functions on $\mathrm{GL}_3(K)Z_3(\mathbb A_K)\backslash\mathrm{GL}_3(\mathbb A_K)$, where $Z_3$ is the center of $\mathrm{GL}_3$ and the action is right translation (not covered in Gelbart and Jacquet, 1978, §9.2)
- Prove that $\mathcal V_\sigma$ can be realized by slowly increasing smooth functions with character-twist data $\mathcal D_\sigma$ (used without proof in Gelbart and Jacquet, 1978, §9.2, citing Jacquet, Piatetski-Shapiro and Shalika, Automorphic forms on GL(3), §13)
- Prove that $\sigma_v$ admits a local adjoint lift at each finite place $v$ where $\sigma_v$ is supercuspidal and has no nontrivial quadratic self-twist (not covered in Gelbart and Jacquet, 1978, §9.4)
- Define $B=\bigotimes'_v B_v$ by choosing a local adjoint lift $B_v$ of $\sigma_v$ at each place and the unramified lift at almost all places (Gelbart and Jacquet, 1978, §3.6)
- Prove that $L(s,B\otimes\chi)=L_2(s,\sigma,\chi)$ for every idele class character $\chi$ of $K$, where the left-hand side is the standard Euler product of $B$ (Gelbart and Jacquet, 1978, §3.8)
- Prove that $\varepsilon(s,B\otimes\chi)=\varepsilon_2(s,\sigma,\chi)$ for every idele class character $\chi$ of $K$, where the left-hand side is the product of the local standard epsilon factors of $B$ (Gelbart and Jacquet, 1978, §3.8)
- Prove that $L(s,B_v\otimes\chi_v)=1$ for every $v\in T$ and every sufficiently ramified quasicharacter $\chi_v$ of $K_v^\times$ (used without proof in Gelbart and Jacquet, 1978, §9.5, citing Jacquet, Piatetski-Shapiro and Shalika, §5.1)
- Prove that $\varepsilon(s,B_v\otimes\chi_v;\psi_v)=\varepsilon(s,\chi_v;\psi_v)^3$ for every $v\in T$ and every sufficiently ramified $\chi_v$, where $\psi_v$ is a nontrivial additive character of $K_v$ (used without proof in Gelbart and Jacquet, 1978, §9.5, citing Jacquet, Piatetski-Shapiro and Shalika, §5.1)
- Prove that $L(1,\tau\otimes\mu^{-1})\ne0$ whenever $\tau$ is a unitary cuspidal automorphic representation of $\mathrm{GL}_2(\mathbb A_K)$ and $\mu$ is a unitary idele class character of $K$ (used without proof in Gelbart and Jacquet, 1978, §9.6, citing Jacquet and Shalika)
- Prove that every pair of inducing data $(\tau,\mu)$ to which the preceding non-vanishing input is applied in the noncuspidal alternatives for $A'$ satisfies its unitarity hypotheses (not covered in Gelbart and Jacquet, 1978, §9.6)
- Prove that the fourth noncuspidal alternative in the classification of the automorphic realization $\mathcal V_\sigma$ cannot occur (stated without proof in Gelbart and Jacquet, 1978, §9.7)
- Prove that the remaining noncuspidal alternatives for $A'$ imply $\sigma\otimes\chi\cong\sigma$ for some nontrivial idele class character $\chi$ of $K$ (not covered in Gelbart and Jacquet, 1978, §§9.6–9.8)
- Prove that $A'_v\cong B_v$ for every $v\in T$ once $A'$ is cuspidal (not covered in Gelbart and Jacquet, 1978, §9.8)

## Sources

S. Gelbart and H. Jacquet, A relation between automorphic representations of GL(2) and GL(3), Ann. Sci. École Norm. Sup. (4) 11, 471–542, 1978, [Numdam](https://www.numdam.org/item/ASENS_1978_4_11_4_471_0/): Proposition 3.2, Proposition 3.3(1)–(2), §§3.5–3.6, §3.8, §8, Theorem 8.1, §§9.1–9.2, Theorem 9.3(2)–(3), §§9.4–9.8.
