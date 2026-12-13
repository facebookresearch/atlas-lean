# The algebraic closure of K inside B_dR^+

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, $K_0 = W(k)[1/p] \subset W(R)[1/p] \subset B_{\mathrm{dR}}^+$, and $\theta \colon B_{\mathrm{dR}}^+ \to C$ as in [The ring B_dR^+ is a complete discrete valuation ring with residue field C](b-dr-plus.md). There is a unique $K_0$-algebra embedding $\bar K \to B_{\mathrm{dR}}^+$ whose composite with $\theta$ is the inclusion $\bar K \subset C$. It is $G_K$-equivariant, its image meets $\operatorname{Fil}^1 B_{\mathrm{dR}}$ only in $0$, and through it $K \subset B_{\mathrm{dR}}^+$. For $K = \mathbb{Q}_p$ and $C = \mathbb{C}_p$ the embedding is [The embedding `ℚ̄_p → B_dR^+`](../../../fontaine-s-map-and-de-rham-period-rings/padic-alg-cl-to-bde-rham-plus.md).

## Depends on

- [The ring B_dR^+ is a complete discrete valuation ring with residue field C](b-dr-plus.md)

## Proof depends on

- Hensel's lemma in the complete discrete valuation ring $B_{\mathrm{dR}}^+$ over $K_0$: $\bar K$ is a subfield of the residue field $C$ that is separable algebraic over $K_0$, so it lifts uniquely to a subfield over $K_0$; uniqueness of the lift gives $G_{K_0}$-equivariance, hence $G_K$-equivariance, and injectivity of $\theta$ on the image gives $\bar K \cap \operatorname{Fil}^1 = 0$.

## Remarks

- See also on main: [The embedding `ℚ̄_p → B_dR^+`](../../../fontaine-s-map-and-de-rham-period-rings/padic-alg-cl-to-bde-rham-plus.md).

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: §4.4, Lemma 4.4.10 with its proof ($B_{\mathrm{dR}}^+$ contains a unique copy of $\bar K$ over $K_0$ lifting it from the residue field, compatibly with $G_{K_0}$, pp. 62–63).
- For comparison, J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §6.2.2, Remark 6.16 (end), Lemma 6.17 (p. 142), Remark 6.18 with (6.12)–(6.13) (pp. 142–143).
