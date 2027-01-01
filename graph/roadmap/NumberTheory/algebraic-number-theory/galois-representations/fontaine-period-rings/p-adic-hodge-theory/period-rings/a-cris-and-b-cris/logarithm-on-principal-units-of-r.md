# The image U of the principal units of R under Fontaine's logarithm

Let $\log[\cdot]$ be Fontaine's logarithm of [Fontaine's logarithm log[·] on (Frac R)^×](fontaine-logarithm.md) and put $U = \log[U_R^+] \subset B_{\mathrm{cris}}^+$; then $U \subset (B_{\mathrm{cris}}^+)^{\varphi = p}$ and $t = \log[\varepsilon] \in U$. The kernel of $\log$ on $R^\times$ is the image of $\bar k^\times$, and $\log \colon U_R^+ \to U$ is an isomorphism. For $x \in U_R^+$, $\theta(\log[x]) = \log x^{(0)}$, with $\log$ the logarithm of [The Iwasawa logarithm on C^×](p-adic-logarithm-on-c.md). The rows

$$0 \to \varepsilon^{\mathbb{Q}_p} \to U_R^+ \xrightarrow{x \mapsto \log x^{(0)}} C \to 0, \qquad 0 \to \mathbb{Q}_p t \to U \xrightarrow{\theta} C \to 0$$

are exact and identified by $\log$, where $\varepsilon^{\mathbb{Q}_p}$ is the image of $\mathbb{Q}_p \otimes_{\mathbb{Z}_p} \varepsilon^{\mathbb{Z}_p}$ in $U_R^+$. Consequently, inside $B_{\mathrm{dR}}^+$,

$$U \cap \operatorname{Fil}^1 B_{\mathrm{dR}} = \mathbb{Q}_p t = \mathbb{Q}_p(1), \qquad U + \operatorname{Fil}^1 B_{\mathrm{dR}} = B_{\mathrm{dR}}^+ \qquad (7.16).$$

See also: [`log(1 + y)`](../../../fontaine-s-map-and-de-rham-period-rings/log-one-add.md).

## Depends on

- [Fontaine's ring R and its valuation](../ring-r-and-b-dr/the-ring-r.md), for $C$, $R$ and the coordinate $x^{(0)}$
- [Valuation subgroups of Fontaine's unit group](../ring-r-and-b-dr/valuation-subgroups-of-fontaines-unit-group.md)
- [p-adic exponentiation on principal units of Fontaine's ring](../ring-r-and-b-dr/p-adic-exponentiation-on-principal-units-of-fontaines-ring.md), for the $\mathbb{Z}_p$-powers of principal units; the rationalization $\mathbb{Q}_p\otimes_{\mathbb{Z}_p}U_R^1\simeq U_R^+$ behind $\varepsilon^{\mathbb{Q}_p}$ is a step of its Expansion
- [The residue section in Fontaine's ring](../ring-r-and-b-dr/residue-section-in-fontaines-ring.md)
- [The element ε of R and the cyclotomic character](../ring-r-and-b-dr/the-element-epsilon.md), for $\varepsilon^{\mathbb{Z}_p}$
- [Cyclotomic character and Tate twists](../../../../cyclotomic-character/exists-cyclotomic-character-tate-twists.md), for $\mathbb{Q}_p(1)$
- [The ring B_dR^+ is a complete discrete valuation ring with residue field C](../ring-r-and-b-dr/b-dr-plus.md), for $\theta$ and the filtration
- [The element t = log[ε] of B_dR^+](../ring-r-and-b-dr/the-element-t.md)
- [The ring A_cris and its embedding in B_dR^+](a-cris.md), for $B_{\mathrm{cris}}^+ \subset B_{\mathrm{dR}}^+$
- [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](frobenius-on-b-cris.md), for $\varphi$
- [Fontaine's logarithm log[·] on (Frac R)^×](fontaine-logarithm.md)
- [The Iwasawa logarithm on C^×](p-adic-logarithm-on-c.md)

## Proof depends on

- [The multiplicative group of the fraction field of Fontaine's ring](../ring-r-and-b-dr/multiplicative-group-of-the-fraction-field-of-fontaines-ring.md), for the description by compatible coordinates
- [Residue and principal factors of Fontaine's unit group](../ring-r-and-b-dr/residue-and-principal-factors-of-fontaines-unit-group.md), for the splitting into factors
- [Fontaine's logarithm](fontaine-logarithm.md), for the series and injectivity on $U_R^1$, the scaling and vanishing formulas (7.13)–(7.14), the value at $\varepsilon$ and the Frobenius formula
- [The embedding of A_cris](a-cris.md), for the $p$-adic completion and the restriction of $\theta$ to $A_{\mathrm{cris}}$ with values in $\mathcal{O}_C$
- [Fontaine's map θ and its surjectivity](../ring-r-and-b-dr/fontaine-s-map-theta.md), for the value of $\theta$ on Teichmüller representatives
- [The Iwasawa logarithm](p-adic-logarithm-on-c.md), for the series, scaling, surjectivity and kernel on $1 + \mathfrak{m}_C$
- [Fontaine's ring R and its valuation](../ring-r-and-b-dr/the-ring-r.md), for perfectness of $R$ and surjectivity of the zeroth projection
- [The element ε](../ring-r-and-b-dr/the-element-epsilon.md), for its membership in $U_R^1$ and the primitivity of its coordinates
- [Cyclotomic character and Tate twists](../../../../cyclotomic-character/exists-cyclotomic-character-tate-twists.md), for the identification of compatible systems of roots of unity using a choice of primitive roots
- [The element t](../ring-r-and-b-dr/the-element-t.md), for the logarithm of $\varepsilon^\lambda$ with $\lambda \in \mathbb{Z}_p$ and the Galois action on $t$
- [The residue map of B_dR^+](../ring-r-and-b-dr/b-dr-plus.md), for its kernel $\operatorname{Fil}^1 B_{\mathrm{dR}}$

## Expansion

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by Fontaine, *Le corps des périodes p-adiques*, Astérisque 223, Exposé II (locator to be checked).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.1.4, Definition 7.11, Lemma 7.12 with (7.16), and Remark 7.13 (p. 160).
