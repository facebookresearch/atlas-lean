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

## Expansion

- Prove that $\sigma_v$ admits a local adjoint lift when $K_v$ is archimedean (Gelbart and Jacquet, 1978, Proposition 3.2)
- Prove that $\sigma_v$ admits a local adjoint lift at a finite place $v$ if $\sigma_v$ is not supercuspidal (Gelbart and Jacquet, 1978, Proposition 3.3(2))
- Prove that $\sigma_v$ admits a local adjoint lift at a finite place $v$ if $\sigma_v$ is supercuspidal and admits a nontrivial quadratic self-twist (Gelbart and Jacquet, 1978, Proposition 3.3(2))
- Prove that two local adjoint lifts of $\sigma_v$ at a finite place $v$ are equivalent (used without proof in Gelbart and Jacquet, 1978, Proposition 3.3(1), citing Jacquet, Piatetski-Shapiro and Shalika, Lemma 7.5.3)
- Prove that an unramified $\sigma_v$ with Satake parameter $\operatorname{diag}(\alpha_v,\beta_v)$ admits an unramified local adjoint lift with Satake parameter $\operatorname{diag}(\alpha_v/\beta_v,1,\beta_v/\alpha_v)$ (Gelbart and Jacquet, 1978, §3.5)
- Prove that $L_2(s,\sigma_v,\chi_v)=1$ and $\varepsilon_2(s,\sigma_v,\chi_v;\psi_v)=\varepsilon(s,\chi_v;\psi_v)^3$ for every sufficiently ramified quasicharacter $\chi_v$ at a finite extraordinary place $v$ (used without proof in Gelbart and Jacquet, 1978, §9.4, citing Jacquet, Piatetski-Shapiro and Shalika, Theorem 5.6, and Jacquet, Theorem 16.1)
- Prove that an irreducible generic representation of $\mathrm{GL}_3$ of a non-archimedean local field whose twisted gamma factors are monomials in $q^{-s}$, with $q$ the cardinality of the [residue field](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md), is supercuspidal (used without proof in Gelbart and Jacquet, 1978, §9.4, citing Jacquet, Piatetski-Shapiro and Shalika, §7)
- Prove that $\sigma_v$ admits a local adjoint lift at every finite extraordinary place $v$, meaning that $\sigma_v$ is supercuspidal and admits no nontrivial quadratic self-twist (Gelbart and Jacquet, 1978, §9.4)
- Define $S$ as the finite set of finite places $v$ where $\sigma_v$ is not a quasicharacter twist of an unramified representation (Gelbart and Jacquet, 1978, §8)
- Define $T=S$ when $S\ne\varnothing$ and $T=\{w\}$ otherwise, where $w$ is a fixed finite place (Gelbart and Jacquet, 1978, §9.5)
- Define $B_v$ at every place $v$ as a local adjoint lift of $\sigma_v$ (Gelbart and Jacquet, 1978, §9.5)
- Define $\xi_v=B_v$ when $B_v$ is generic, and otherwise define $\xi_v$ as the induced representation of which $B_v$ is the irreducible quotient (Gelbart and Jacquet, 1978, (9.1.2))
- Define $B^T=\bigotimes'_{v\notin T}B_v$ (Gelbart and Jacquet, 1978, §9.1)
- Define $\xi^T=\bigotimes'_{v\notin T}\xi_v$ (Gelbart and Jacquet, 1978, §9.1)
- Prove that $L(s,B^T,\chi)=\prod_{v\notin T}L(s,B_v\otimes\chi_v)$ and $L(s,\widetilde{B}^T,\chi)$ are entire and bounded in vertical strips for every idele class character $\chi$ of $K$ that is sufficiently ramified at every place of $T$ (Gelbart and Jacquet, 1978, Theorem 8.1)
- Prove that $L(s,B_v\otimes\chi_v)=1$ for every $v\in T$ and every sufficiently ramified quasicharacter $\chi_v$ of $K_v^\times$ (used without proof in Gelbart and Jacquet, 1978, §9.5, citing Jacquet, Piatetski-Shapiro and Shalika, §5.1)
- Prove that $\varepsilon(s,B_v\otimes\chi_v;\psi_v)=\varepsilon(s,\chi_v;\psi_v)^3$ for every $v\in T$ and every sufficiently ramified $\chi_v$, where $\psi_v$ is a nontrivial additive character of $K_v$ (used without proof in Gelbart and Jacquet, 1978, §9.5, citing Jacquet, Piatetski-Shapiro and Shalika, §5.1)
- Prove that $L(s,B^T,\chi)=\prod_{v\notin T}\varepsilon(s,B_v\otimes\chi_v;\psi_v)\prod_{v\in T}\varepsilon(s,\chi_v;\psi_v)^3\,L(1-s,\widetilde{B}^T,\chi^{-1})$ for every such $\chi$ (Gelbart and Jacquet, 1978, §9.5)
- Prove that if $L(s,B^T,\chi)$ and $L(s,\widetilde{B}^T,\chi)$ are entire and bounded in vertical strips and satisfy $L(s,B^T,\chi)=\prod_{v\notin T}\varepsilon(s,B_v\otimes\chi_v;\psi_v)\prod_{v\in T}\varepsilon(s,\chi_v;\psi_v)^3\,L(1-s,\widetilde{B}^T,\chi^{-1})$ for every idele class character $\chi$ sufficiently ramified at every place of $T$, then there is a space $\mathcal V$ of slowly increasing smooth functions on $\mathrm{GL}_3(K)Z_3(\mathbb A_K)\backslash\mathrm{GL}_3(\mathbb A_K)$, where $Z_3$ is the center of $\mathrm{GL}_3$, invariant under the Hecke algebra away from $T$ and realizing $\xi^T$ (used without proof in Gelbart and Jacquet, 1978, §9.2, citing Jacquet, Piatetski-Shapiro and Shalika, §13)
- Prove that either the functions of $\mathcal V$ are cusp forms, or the constant term of $\mathcal V$ along the unipotent radical of the parabolic subgroup of type $(2,1)$ or $(1,2)$ is nonzero while that along the upper triangular unipotent subgroup vanishes, or the constant term along the upper triangular unipotent subgroup is nonzero (Gelbart and Jacquet, 1978, §9.2)
- Prove that if the constant term of $\mathcal V$ along the upper triangular unipotent subgroup is nonzero, then $\xi^T$ shares its unramified components with a representation induced from the Borel subgroup and three idele class quasicharacters $\nu_1,\nu_2,\nu_3$ with $\nu_1\nu_2\nu_3=1$ (used without proof in Gelbart and Jacquet, 1978, §9.2, citing Jacquet, Piatetski-Shapiro and Shalika, §13)
- Prove that, when $\sigma\otimes\chi\not\cong\sigma$ for every nontrivial idele class character $\chi$ of $K$, the constant term of $\mathcal V$ along the upper triangular unipotent subgroup vanishes (Gelbart and Jacquet, 1978, §9.7)
- Prove that if the constant term of $\mathcal V$ along the upper triangular unipotent subgroup vanishes and its constant term along the unipotent radical of the parabolic subgroup of type $(2,1)$ is nonzero, then $\xi^T$ shares its unramified components with a representation induced from that parabolic subgroup, an idele class quasicharacter $\mu$ and a cuspidal automorphic representation $\tau$ of $\mathrm{GL}_2(\mathbb A_K)$ (used without proof in Gelbart and Jacquet, 1978, §9.2, citing Jacquet, Piatetski-Shapiro and Shalika, proof of (13.8))
- Prove that $L(1,\tau\otimes\mu^{-1})\ne0$ for a unitary cuspidal automorphic representation $\tau$ of $\mathrm{GL}_2(\mathbb A_K)$ and a unitary idele class character $\mu$ (used without proof in Gelbart and Jacquet, 1978, §9.6, citing Jacquet and Shalika, 1976, A non-vanishing theorem for zeta functions of $\mathrm{GL}_n$)
- Prove that if the constant term of $\mathcal V$ along the upper triangular unipotent subgroup vanishes and $\sigma\otimes\chi\not\cong\sigma$ for every nontrivial idele class character $\chi$ of $K$, then the constant term of $\mathcal V$ along the unipotent radical of the parabolic subgroup of type $(2,1)$ vanishes (Gelbart and Jacquet, 1978, §9.6)
- Prove that if the constant term of $\mathcal V$ along the upper triangular unipotent subgroup vanishes and its constant term along the unipotent radical of the parabolic subgroup of type $(1,2)$ is nonzero, then $\xi^T$ shares its unramified components with a representation induced from that parabolic subgroup, a cuspidal automorphic representation of $\mathrm{GL}_2(\mathbb A_K)$ and an idele class quasicharacter (stated without proof in Gelbart and Jacquet, 1978, §9.2)
- Prove that if the constant term of $\mathcal V$ along the upper triangular unipotent subgroup vanishes and $\sigma\otimes\chi\not\cong\sigma$ for every nontrivial idele class character $\chi$ of $K$, then the constant term of $\mathcal V$ along the unipotent radical of the parabolic subgroup of type $(1,2)$ vanishes (stated without proof in Gelbart and Jacquet, 1978, §9.6)
- Prove that, when $\sigma\otimes\chi\not\cong\sigma$ for every nontrivial idele class character $\chi$ of $K$, the functions of $\mathcal V$ are cusp forms spanning a cuspidal automorphic representation $A$ of $\mathrm{GL}_3(\mathbb A_K)$ with $A_v\cong B_v$ for every $v\notin T$ (Gelbart and Jacquet, 1978, §9.8)
- Prove that $A_v\cong B_v$ for every $v\in T$ (Gelbart and Jacquet, 1978, §9.8)

## Sources

S. Gelbart and H. Jacquet, A relation between automorphic representations of GL(2) and GL(3), Ann. Sci. École Norm. Sup. (4) 11, 471–542, 1978, [Numdam](https://www.numdam.org/item/ASENS_1978_4_11_4_471_0/): Proposition 3.2, Proposition 3.3(1)–(2), §§3.5–3.6, §3.8, §8, Theorem 8.1, §§9.1–9.2, Theorem 9.3(2)–(3), §§9.4–9.8.
