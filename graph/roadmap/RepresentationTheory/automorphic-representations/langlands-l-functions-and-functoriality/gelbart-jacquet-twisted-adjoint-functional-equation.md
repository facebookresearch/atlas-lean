# Meromorphic continuation and functional equation of twisted adjoint L-functions

Let $K$ be a number field, write $\mathbb A_K$ for its adele ring, and let $\sigma=\bigotimes'_v\sigma_v$ be a [cuspidal automorphic representation](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md) of $\mathrm{GL}_2(\mathbb A_K)$. Let $\chi=\bigotimes_v\chi_v$ be an idele class character of $K$, and let $\psi_v$ be the local components of a nontrivial additive character of $K\backslash\mathbb A_K$. Write $\widetilde\sigma$ for the contragredient. Use the [local factors $L_2$ and $\varepsilon_2$](gelbart-jacquet-local-adjoint-lift.md).

The Euler product
$$
L_2(s,\sigma,\chi)=\prod_v L_2(s,\sigma_v,\chi_v)
$$
has meromorphic continuation to $\mathbb C$ and satisfies
$$
L_2(s,\sigma,\chi)=\varepsilon_2(s,\sigma,\chi)L_2(1-s,\sigma,\chi^{-1}),
\qquad
\varepsilon_2(s,\sigma,\chi)=\prod_v\varepsilon_2(s,\sigma_v,\chi_v;\psi_v).
$$

## Depends on

- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md)
- [Local adjoint lift and its defining factors](gelbart-jacquet-local-adjoint-lift.md)

## Proof depends on

- [Rankin–Selberg L-functions for GLₙ × GLₘ](../automorphic-representations-of-gl-n/rankin-selberg-l-functions-for-gl-n.md)
- [Global functional equation and meromorphic continuation of Hecke L-functions](../abelian-langlands-and-tate-thesis/global-functional-equation-hecke-l-functions.md)
- [Local adjoint lift and its defining factors](gelbart-jacquet-local-adjoint-lift.md)

## Expansion

- Prove that $\prod_v L_2(s,\sigma_v,\chi_v)$ converges in a right half-plane (Gelbart and Jacquet, 1978, §3.8)
- Prove that $L(s,(\sigma\otimes\chi)\times\widetilde\sigma)=L(s,\chi)\prod_v L_2(s,\sigma_v,\chi_v)$ in a right half-plane, where the left-hand side is a global Rankin–Selberg L-function and $L(s,\chi)$ is a Hecke L-function (Gelbart and Jacquet, 1978, (3.1.1) and (3.8.1))
- Prove that all but finitely many $\varepsilon_2(s,\sigma_v,\chi_v;\psi_v)$ equal one (stated without proof in Gelbart and Jacquet, 1978, §3.8)
- Prove that $\varepsilon(s,(\sigma\otimes\chi)\times\widetilde\sigma)=\varepsilon(s,\chi)\prod_v\varepsilon_2(s,\sigma_v,\chi_v;\psi_v)$, where the left-hand side is the global Rankin–Selberg epsilon factor and $\varepsilon(s,\chi)$ is the global Hecke epsilon factor (Gelbart and Jacquet, 1978, (3.1.2) and (3.8.2))
- Prove that $L_2(s,\sigma,\chi)$ continues meromorphically to $\mathbb C$ and satisfies $L_2(s,\sigma,\chi)=\varepsilon_2(s,\sigma,\chi)L_2(1-s,\sigma,\chi^{-1})$, by dividing the functional equation of $L(s,(\sigma\otimes\chi)\times\widetilde\sigma)$ ([Rankin–Selberg L-functions for GLₙ × GLₘ](../automorphic-representations-of-gl-n/rankin-selberg-l-functions-for-gl-n.md)) by that of $L(s,\chi)$ ([Global functional equation and meromorphic continuation of Hecke L-functions](../abelian-langlands-and-tate-thesis/global-functional-equation-hecke-l-functions.md)) (Gelbart and Jacquet, 1978, §3.8, p. 492)

## Sources

S. Gelbart and H. Jacquet, A relation between automorphic representations of GL(2) and GL(3), Ann. Sci. École Norm. Sup. (4) 11, 471–542, 1978, [Numdam](https://www.numdam.org/item/ASENS_1978_4_11_4_471_0/): §3.8.

Version read for the located steps: the Numdam scan of the article (73 pages, fetched 18 December 2026), SHA-256 319347503f91fe22bec22ce7519b9ebaf09921ec4de8756c51d155864b4fc16a.
