# Local adjoint lift and its defining factors

Let $F$ be a local field, let $\psi:F\to\mathbb{C}^\times$ be a nontrivial additive character, and let $\sigma$ be an irreducible admissible representation of $\mathrm{GL}_2(F)$. For any representation $\rho$, write $\widetilde{\rho}$ for its contragredient. Let $\chi:F^\times\to\mathbb{C}^\times$ be a quasicharacter. Write $L(s,\rho)$ and $\varepsilon(s,\rho;\psi)$ for local standard factors, and $L(s,\rho_1\times\rho_2)$ and $\varepsilon(s,\rho_1\times\rho_2;\psi)$ for [local Rankin–Selberg factors](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/l-and-epsilon-factors-of-pairs.md). Set

$$
L_2(s,\sigma,\chi)
=
\frac{L(s,(\sigma\otimes\chi)\times\widetilde{\sigma})}{L(s,\chi)},
\qquad
\varepsilon_2(s,\sigma,\chi;\psi)
=
\frac{\varepsilon(s,(\sigma\otimes\chi)\times\widetilde{\sigma};\psi)}
{\varepsilon(s,\chi;\psi)}.
$$

Call an irreducible admissible representation $A$ of $\mathrm{GL}_3(F)$ a local adjoint lift of $\sigma$ if its central quasicharacter is trivial, $A\cong\widetilde{A}$, and, for every $\chi$,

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

- Prove that the defining factor identities for a local adjoint lift are independent of the choice of nontrivial additive character $\psi$ (Gelbart and Jacquet, 1978, §3.1)
- Prove that a local adjoint lift of $\sigma$ is also a local adjoint lift of $\sigma\otimes\nu$ for every quasicharacter $\nu$ of $F^\times$ (Gelbart and Jacquet, 1978, §3.1)
- Prove that $\sigma$ admits a local adjoint lift when $F$ is archimedean (Gelbart and Jacquet, 1978, Proposition 3.2)
- Prove that a local adjoint lift over a non-archimedean field is unique up to equivalence whenever it exists (used without proof in Gelbart and Jacquet, 1978, Proposition 3.3(1), citing [JPSS], Lemma 7.5.3)
- Prove that an unramified $\sigma$ with Satake parameter $\operatorname{diag}(\alpha,\beta)$ has an unramified local adjoint lift with Satake parameter $\operatorname{diag}(\alpha/\beta,1,\beta/\alpha)$ (Gelbart and Jacquet, 1978, §3.5)

## Sources

S. Gelbart and H. Jacquet, A relation between automorphic representations of GL(2) and GL(3), Ann. Sci. École Norm. Sup. (4) 11, 471–542, 1978, [Numdam](https://www.numdam.org/item/ASENS_1978_4_11_4_471_0/): §3.1, Definition 3.1.3, Proposition 3.2, Proposition 3.3(1), §3.5.
