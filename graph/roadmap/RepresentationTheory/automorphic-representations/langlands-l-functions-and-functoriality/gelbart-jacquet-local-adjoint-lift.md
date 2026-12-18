# Local adjoint lift and its defining factors

Let $F$ be a local field, let $\psi:F\to\mathbb{C}^\times$ be a nontrivial additive character, and let $\sigma$ be an irreducible admissible representation of $\mathrm{GL}_2(F)$. For a representation $\rho$, write $\widetilde{\rho}$ for its contragredient. Let $\chi:F^\times\to\mathbb{C}^\times$ be a quasicharacter. Write $L(s,\rho)$ and $\varepsilon(s,\rho;\psi)$ for local standard factors. When $F$ is non-archimedean, use the [local Rankin–Selberg factors of pairs](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/l-and-epsilon-factors-of-pairs.md); when $F$ is archimedean, use archimedean Rankin–Selberg factors. Denote these factors by $L(s,\rho_1\times\rho_2)$ and $\varepsilon(s,\rho_1\times\rho_2;\psi)$, respectively. Set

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

## Expansion

- Define the archimedean Rankin–Selberg L-factor $L(s,\rho_1\times\rho_2)$ for $F=\mathbb R$ or $F=\mathbb C$ using Jacquet's archimedean L-factors (Gelbart and Jacquet, 1978, (1.4.4) and (1.10))
- Define the archimedean Rankin–Selberg epsilon-factor $\varepsilon(s,\rho_1\times\rho_2;\psi)$ for $F=\mathbb R$ or $F=\mathbb C$ using Jacquet's archimedean epsilon-factors (Gelbart and Jacquet, 1978, (1.4.4) and (1.10))

## Sources

S. Gelbart and H. Jacquet, A relation between automorphic representations of GL(2) and GL(3), Ann. Sci. École Norm. Sup. (4) 11, 471–542, 1978, [Numdam](https://www.numdam.org/item/ASENS_1978_4_11_4_471_0/): §3.1, Definition 3.1.3.

Version read for the located steps: the Numdam scan of the article (73 pages, fetched 18 December 2026), SHA-256 319347503f91fe22bec22ce7519b9ebaf09921ec4de8756c51d155864b4fc16a.
