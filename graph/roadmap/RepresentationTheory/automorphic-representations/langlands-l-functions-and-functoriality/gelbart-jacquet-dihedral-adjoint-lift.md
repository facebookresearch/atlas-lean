# Automorphic noncuspidal adjoint lift in the quadratic self-twist case

Let $K$ be a number field, write $\mathbb{A}_K$ for its adele ring, and let $\sigma=\bigotimes'_v\sigma_v$ be a [cuspidal automorphic representation](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md) of $\mathrm{GL}_2(\mathbb{A}_K)$. Suppose that $\sigma\otimes\eta\cong\sigma$ for a nontrivial character $\eta$ of $K^\times\backslash\mathbb{A}_K^\times$.

There exists an automorphic noncuspidal representation $A=\bigotimes'_vA_v$ of $\mathrm{GL}_3(\mathbb{A}_K)$ such that $A_v$ is a [local adjoint lift](gelbart-jacquet-local-adjoint-lift.md) of $\sigma_v$ at every place $v$.

## Depends on

- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md)
- [Local adjoint lift and its defining factors](gelbart-jacquet-local-adjoint-lift.md)

## Proof depends on

- [Local adjoint lift and its defining factors](gelbart-jacquet-local-adjoint-lift.md)
- [Dihedral automorphic induction from quadratic extensions to GL₂](hecke-dihedral-automorphic-induction-gl2.md)

## Expansion

- Prove that $\eta^2=1$ (Gelbart and Jacquet, 1978, §3.7)
- Define $E/K$ as the quadratic extension determined by $\eta$ (Gelbart and Jacquet, 1978, §3.7)
- Define $\theta$ as an idele class quasicharacter of $E^\times\backslash\mathbb{A}_E^\times$ with $\sigma\cong\mathrm{AI}_{E/K}(\theta)$, the [dihedral automorphic induction](hecke-dihedral-automorphic-induction-gl2.md) of $\theta$ (Gelbart and Jacquet, 1978, §3.7)
- Define $\theta'$ as the Galois conjugate of $\theta$ (Gelbart and Jacquet, 1978, §3.7)
- Prove that the local adjoint lifts are obtained by parabolic induction of the degree-two representation attached to $\theta(\theta')^{-1}$ together with $\eta$, using the parabolic subgroup of $\mathrm{GL}_3$ with block sizes $(2,1)$ (Gelbart and Jacquet, 1978, §3.7)
- Prove that the resulting induced representation $A$ of $\mathrm{GL}_3(\mathbb{A}_K)$ is automorphic (used without proof in Gelbart and Jacquet, 1978, §3.7, citing [La 5])
- Prove that $L(s,A\otimes\chi)=L(s,\theta(\theta')^{-1}(\chi\circ N_{E/K}))L(s,\eta\chi)$ for every idele class character $\chi$ of $K$, where $N_{E/K}$ is the idele norm, the left side is the standard L-function, and the right-hand factors are Hecke L-functions (Gelbart and Jacquet, 1978, Remark 9.9)
- Prove that $L(s,A\otimes\eta)$ has a pole (Gelbart and Jacquet, 1978, Remark 9.9)

## Sources

S. Gelbart and H. Jacquet, A relation between automorphic representations of GL(2) and GL(3), Ann. Sci. École Norm. Sup. (4) 11, 471–542, 1978, [Numdam](https://www.numdam.org/item/ASENS_1978_4_11_4_471_0/): §3.7, Remark 9.9.
