# Automorphic noncuspidal adjoint lift in the quadratic self-twist case

Let $K$ be a number field, write $\mathbb A_K$ for its adele ring, and let $\sigma=\bigotimes'_v\sigma_v$ be a [cuspidal automorphic representation](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md) of $\mathrm{GL}_2(\mathbb A_K)$. Suppose that $\sigma\otimes\eta\cong\sigma$ for a nontrivial idele class character $\eta$ of $K$.

The character $\eta$ is quadratic. Let $E/K$ be its associated quadratic extension, let $\theta$ be an idele class quasicharacter of $E$ such that $\sigma\cong\mathrm{AI}_{E/K}(\theta)$, and let $\theta'$ be the conjugate of $\theta$ under the nontrivial element of $\operatorname{Gal}(E/K)$. Write $\pi(\theta(\theta')^{-1})=\mathrm{AI}_{E/K}(\theta(\theta')^{-1})$ for the degree-two automorphic representation attached to that character, allowing it to be noncuspidal. Let $P$ be the standard parabolic subgroup of $\mathrm{GL}_3$ with Levi subgroup $\mathrm{GL}_2\times\mathrm{GL}_1$, and let $\operatorname{Ind}$ denote adelic parabolic induction.

There is an automorphic noncuspidal representation
$$
A\cong\operatorname{Ind}\bigl(\mathrm{GL}_3(\mathbb A_K),P;\pi(\theta(\theta')^{-1}),\eta\bigr)
$$
whose local components $A_v$ are [local adjoint lifts](gelbart-jacquet-local-adjoint-lift.md) of $\sigma_v$ at every place.

## Depends on

- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md)
- [Local adjoint lift and its defining factors](gelbart-jacquet-local-adjoint-lift.md)
- [Dihedral automorphic induction from quadratic extensions to GL₂](hecke-dihedral-automorphic-induction-gl2.md)

## Proof depends on

- [Local adjoint lift and its defining factors](gelbart-jacquet-local-adjoint-lift.md)
- [Dihedral automorphic induction from quadratic extensions to GL₂](hecke-dihedral-automorphic-induction-gl2.md)
- [Godement–Jacquet global L-function and functional equation for GLₙ](godement-jacquet-global-l-function-and-functional-equation.md)
- [Automorphic Langlands L-function](automorphic-langlands-l-function.md)

## Expansion

- Prove that $\eta^2=1$ (stated without proof in Gelbart and Jacquet, 1978, §3.7)
- Define $E/K$ as the quadratic extension associated with $\eta$ (Gelbart and Jacquet, 1978, §3.7)
- Define $\theta$ as an idele class quasicharacter of $E$ such that $\sigma\cong\mathrm{AI}_{E/K}(\theta)$, where $\mathrm{AI}_{E/K}$ is [dihedral automorphic induction](hecke-dihedral-automorphic-induction-gl2.md) (Gelbart and Jacquet, 1978, §3.7)
- Define $\theta'$ as the conjugate of $\theta$ under the nontrivial element of $\operatorname{Gal}(E/K)$ (Gelbart and Jacquet, 1978, §3.7)
- Prove that the displayed induced representation $A$ is automorphic (used without proof in Gelbart and Jacquet, 1978, §3.7, citing Langlands, 1979, On the notion of an automorphic representation, Proposition 2)
- Prove that $A_v$ is a local adjoint lift of $\sigma_v$ at every place $v$ (Gelbart and Jacquet, 1978, §3.7)
- Define $L(s,A\otimes\chi)$ as the twisted [standard L-function](automorphic-langlands-l-function.md) of $A$, where $\chi$ is an idele class character of $K$ (Gelbart and Jacquet, 1978, Remark 9.9)
- Prove that $L(s,A\otimes\chi)=L(s,\theta(\theta')^{-1}(\chi\circ N_{E/K}))L(s,\eta\chi)$ for every idele class character $\chi$ of $K$, where $N_{E/K}:\mathbb A_E^\times\to\mathbb A_K^\times$ is the idele norm and the right-hand factors are Hecke L-functions over $E$ and $K$, respectively (stated without proof in Gelbart and Jacquet, 1978, Remark 9.9)
- Prove that $L(s,A\otimes\eta)$ has a pole (stated without proof in Gelbart and Jacquet, 1978, Remark 9.9)

## Sources

S. Gelbart and H. Jacquet, A relation between automorphic representations of GL(2) and GL(3), Ann. Sci. École Norm. Sup. (4) 11, 471–542, 1978, [Numdam](https://www.numdam.org/item/ASENS_1978_4_11_4_471_0/): §3.3, §3.7, Remark 9.9.

R. P. Langlands, On the notion of an automorphic representation, Proc. Sympos. Pure Math. 33 (1979), part 1, pp. 203–207, [Digital Mathematics Archive](https://sunsite.ubc.ca/DigitalMathArchive/Langlands/pdf/notion-ps.pdf): Proposition 2. Version read: that archive copy (7 pages, fetched 18 December 2026), SHA-256 7d50c084597c6f6aba2fb3fb272fd64395382b36dc25fd1d8a442c72e241995b.

Version read for the located steps: the Numdam scan of the article (73 pages, fetched 18 December 2026), SHA-256 319347503f91fe22bec22ce7519b9ebaf09921ec4de8756c51d155864b4fc16a.
