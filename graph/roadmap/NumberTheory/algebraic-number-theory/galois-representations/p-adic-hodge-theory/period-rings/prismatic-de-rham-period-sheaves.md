# Prismatic de Rham period sheaves

**Definition (Bhatt–Scholze 2023, Construction 6.4).** Let $p$ be a prime, let $K$ be a complete discretely valued extension of $\mathbb{Q}_p$ with perfect residue field, let $\mathcal{O}_K$ be its ring of integers, and set $X=\operatorname{Spf}(\mathcal{O}_K)$. The quasiregular semiperfectoid site $X_{\mathrm{qrsp}}$ is the opposite of the category of $p$-complete $\mathcal{O}_K$-algebras that are quasi-syntomic over $\mathcal{O}_K$ and themselves quasiregular semiperfectoid, with the induced quasi-syntomic topology. A quasiregular semiperfectoid ring is a quasi-syntomic ring admitting a surjection from a perfectoid ring.

For a ring $R$ of $X_{\mathrm{qrsp}}$, write $(\Delta_R,I_R)$ for its absolute prism, the initial bounded prism $(A,J)$ equipped with a map $R\to A/J$. The de Rham period sheaves on $X_{\mathrm{qrsp}}$ have values

$$
B_{\mathrm{dR}}^+(R)=(\Delta_R[1/p])^\wedge_{I_R},
\qquad B_{\mathrm{dR}}(R)=B_{\mathrm{dR}}^+(R)[1/I_R].
$$

The first formula inverts $p$ before completing at the extended prism ideal. The ideal $I_R$ is principal: a perfectoid ring surjecting onto $R$ gives a base prism with principal ideal, and Bhatt–Scholze (2022, Proposition 7.10) identify the absolute prism of $R$ with its relative prismatic cohomology over that prism, with the extended ideal. The second formula inverts the image of any generator of $I_R$.

## Depends on

- [Prisms and prismatic cohomology](../prisms-and-prismatic-cohomology.md), for prisms and their ideals.

## Sources

- B. Bhatt and P. Scholze, “Prismatic F-crystals and crystalline Galois representations,” Cambridge J. Math. 11 (2023), 507–562, [arXiv:2106.14735v2](https://arxiv.org/abs/2106.14735v2), Definition 2.3 and Example 2.5 (p. 5) for the absolute prism, §2 (Definition 2.9 and Proposition 2.14) for the sites, and Construction 6.4 (p. 20) for the period sheaves.
- B. Bhatt and P. Scholze, “Prisms and prismatic cohomology,” Ann. of Math. 196 (2022), [arXiv:1905.08229v4](https://arxiv.org/abs/1905.08229v4), Proposition 7.10 (pp. 59–60) for the identification with the relative prism and its extended ideal.
