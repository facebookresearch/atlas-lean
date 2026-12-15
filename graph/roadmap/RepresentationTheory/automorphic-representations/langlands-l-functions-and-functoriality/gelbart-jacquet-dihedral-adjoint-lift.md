# Automorphic noncuspidal adjoint lift in the quadratic self-twist case

Let $K$ be a number field, write $\mathbb A_K$ for its adele ring, and let $\sigma=\bigotimes'_v\sigma_v$ be a [cuspidal automorphic representation](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md) of $\mathrm{GL}_2(\mathbb A_K)$. Suppose that $\sigma\otimes\eta\cong\sigma$ for a nontrivial idele class character $\eta$ of $K$.

The character $\eta$ is quadratic. Let $E/K$ be its associated quadratic extension, let $\theta$ be an idele class quasicharacter of $E$ such that $\sigma\cong\mathrm{AI}_{E/K}(\theta)$, and let $\theta'$ be the conjugate of $\theta$ under the nontrivial element of $\operatorname{Gal}(E/K)$. Write $\pi(\theta(\theta')^{-1})=\mathrm{AI}_{E/K}(\theta(\theta')^{-1})$ for the degree-two automorphic representation attached to that character, allowing it to be noncuspidal. Let $P_{(2,1)}$ be the standard parabolic subgroup of $\mathrm{GL}_3$ with Levi subgroup $\mathrm{GL}_2\times\mathrm{GL}_1$, and let $\operatorname{Ind}$ denote adelic [parabolic induction](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/parabolic-induction-and-jacquet-functors.md).

There is an automorphic noncuspidal representation
$$
A\cong\operatorname{Ind}\bigl(\mathrm{GL}_3(\mathbb A_K),P_{(2,1)};\pi(\theta(\theta')^{-1}),\eta\bigr)
$$
whose local components $A_v$ are [local adjoint lifts](gelbart-jacquet-local-adjoint-lift.md) of $\sigma_v$ at every place.

## Depends on

- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md)
- [Local adjoint lift and its defining factors](gelbart-jacquet-local-adjoint-lift.md)
- [Parabolic induction and Jacquet functors](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/parabolic-induction-and-jacquet-functors.md)

## Proof depends on

- [Local adjoint lift and its defining factors](gelbart-jacquet-local-adjoint-lift.md)
- [Dihedral automorphic induction from quadratic extensions to GL₂](hecke-dihedral-automorphic-induction-gl2.md)
- [Godement–Jacquet global L-function and functional equation for GLₙ](godement-jacquet-global-l-function-and-functional-equation.md)

## Expansion

- Prove that $\eta^2=1$ (stated without proof in Gelbart and Jacquet, 1978, §3.7)
- Define $E/K$ as the quadratic extension associated with $\eta$ (Gelbart and Jacquet, 1978, §3.7)
- Define $\theta$ as an idele class quasicharacter of $E$ such that $\sigma\cong\mathrm{AI}_{E/K}(\theta)$, where $\mathrm{AI}_{E/K}$ is [dihedral automorphic induction](hecke-dihedral-automorphic-induction-gl2.md) (Gelbart and Jacquet, 1978, §3.7)
- Define $\theta'$ as the conjugate of $\theta$ under the nontrivial element of $\operatorname{Gal}(E/K)$ (Gelbart and Jacquet, 1978, §3.7)
- Prove that the displayed induced representation $A$ is automorphic (used without proof in Gelbart and Jacquet, 1978, §3.7, citing Langlands)
- Prove that, at a place $v$ of $K$ that does not split in $E$, with $w$ the place of $E$ above $v$, the local adjoint lift of $\sigma_v=\pi(\operatorname{Ind}(W_{K_v},W_{E_w},\theta_w))$ is $\operatorname{Ind}(\mathrm{GL}_3(K_v),P_{(2,1)};\pi(\operatorname{Ind}(W_{K_v},W_{E_w},\theta_w(\theta'_w)^{-1})),\eta_v)$, where $W_{K_v}$ and $W_{E_w}$ are the local Weil groups (Gelbart and Jacquet, 1978, §3.7 and (3.3.10)–(3.3.14))
- Prove that, at a place $v$ of $K$ that splits in $E$ into $w_1,w_2$, the local adjoint lift of $\sigma_v=\pi(\theta_{w_1},\theta_{w_2})$ is $\operatorname{Ind}(\mathrm{GL}_3(K_v),P_{(2,1)};\pi(\theta_{w_1}\theta_{w_2}^{-1},\theta_{w_2}\theta_{w_1}^{-1}),\eta_v)$ (Gelbart and Jacquet, 1978, §3.7)
- Define $L(s,A\otimes\chi)$ as the twisted [standard L-function](automorphic-langlands-l-function.md) of $A$, where $\chi$ is an idele class character of $K$ (Gelbart and Jacquet, 1978, Remark 9.9)
- Prove that $L(s,A\otimes\chi)=L(s,\theta(\theta')^{-1}(\chi\circ N_{E/K}))L(s,\eta\chi)$ for every idele class character $\chi$ of $K$, where $N_{E/K}:\mathbb A_E^\times\to\mathbb A_K^\times$ is the idele norm and the right-hand factors are Hecke L-functions over $E$ and $K$, respectively (stated without proof in Gelbart and Jacquet, 1978, Remark 9.9)
- Prove that $L(s,A\otimes\eta)$ has a pole (stated without proof in Gelbart and Jacquet, 1978, Remark 9.9)

## Sources

S. Gelbart and H. Jacquet, A relation between automorphic representations of GL(2) and GL(3), Ann. Sci. École Norm. Sup. (4) 11, 471–542, 1978, [Numdam](https://www.numdam.org/item/ASENS_1978_4_11_4_471_0/): §3.7, Remark 9.9.
