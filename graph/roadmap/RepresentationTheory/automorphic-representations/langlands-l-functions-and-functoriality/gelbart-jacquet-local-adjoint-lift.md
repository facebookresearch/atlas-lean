# Local adjoint lift and its defining factors

Let $F$ be a local field, let $\psi:F\to\mathbb{C}^\times$ be a nontrivial additive character, and let $\sigma$ be an irreducible admissible representation of $\mathrm{GL}_2(F)$. For a representation $\rho$, write $\widetilde{\rho}$ for its contragredient. Let $\chi:F^\times\to\mathbb{C}^\times$ be a quasicharacter. Write $L(s,\rho)$ and $\varepsilon(s,\rho;\psi)$ for local standard factors. When $F$ is non-archimedean, use the [local Rankin–Selberg factors of pairs](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/l-and-epsilon-factors-of-pairs.md); when $F$ is archimedean, use Jacquet's archimedean Rankin–Selberg factors, as used by Gelbart and Jacquet in §3.1. Denote these factors by $L(s,\rho_1\times\rho_2)$ and $\varepsilon(s,\rho_1\times\rho_2;\psi)$, respectively. Set

$$
L_2(s,\sigma,\chi)=\frac{L(s,(\sigma\otimes\chi)\times\widetilde{\sigma})}{L(s,\chi)},
\qquad
\varepsilon_2(s,\sigma,\chi;\psi)=\frac{\varepsilon(s,(\sigma\otimes\chi)\times\widetilde{\sigma};\psi)}{\varepsilon(s,\chi;\psi)}.
$$

An irreducible admissible representation $A$ of $\mathrm{GL}_3(F)$ is a local adjoint lift of $\sigma$ if its central quasicharacter is trivial, $A\cong\widetilde A$, and, for every quasicharacter $\chi$,

$$
L(s,A\otimes\chi)=L_2(s,\sigma,\chi),
\qquad
\varepsilon(s,A\otimes\chi;\psi)=\varepsilon_2(s,\sigma,\chi;\psi).
$$

## Depends on

- [L- and epsilon-factors of pairs](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/l-and-epsilon-factors-of-pairs.md)

## Proof depends on

None.

## Sources

S. Gelbart and H. Jacquet, A relation between automorphic representations of GL(2) and GL(3), Ann. Sci. École Norm. Sup. (4) 11, 471–542, 1978, [Numdam](https://www.numdam.org/item/ASENS_1978_4_11_4_471_0/): §3.1, Definition 3.1.3.
