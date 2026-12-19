# The image U of the principal units of R under Fontaine's logarithm

Let $\log[\cdot]$ be Fontaine's logarithm of [Fontaine's logarithm log[·] on (Frac R)^×](fontaine-logarithm.md) and put $U = \log[U_R^+] \subset B_{\mathrm{cris}}^+$; then $U \subset (B_{\mathrm{cris}}^+)^{\varphi = p}$ and $t = \log[\varepsilon] \in U$. The kernel of $\log$ on $R^\times$ is the image of $\bar k^\times$, and $\log \colon U_R^+ \to U$ is an isomorphism. For $x \in U_R^+$, $\theta(\log[x]) = \log x^{(0)}$, with $\log$ the logarithm of [The Iwasawa logarithm on C^×](p-adic-logarithm-on-c.md). The rows

$$0 \to \varepsilon^{\mathbb{Q}_p} \to U_R^+ \xrightarrow{x \mapsto \log x^{(0)}} C \to 0, \qquad 0 \to \mathbb{Q}_p t \to U \xrightarrow{\theta} C \to 0$$

are exact and identified by $\log$, where $\varepsilon^{\mathbb{Q}_p}$ is the image of $\mathbb{Q}_p \otimes_{\mathbb{Z}_p} \varepsilon^{\mathbb{Z}_p}$ in $U_R^+$. Consequently, inside $B_{\mathrm{dR}}^+$,

$$U \cap \operatorname{Fil}^1 B_{\mathrm{dR}} = \mathbb{Q}_p t = \mathbb{Q}_p(1), \qquad U + \operatorname{Fil}^1 B_{\mathrm{dR}} = B_{\mathrm{dR}}^+ \qquad (7.16).$$

See also: [`log(1 + y)`](../../../fontaine-s-map-and-de-rham-period-rings/log-one-add.md).

## Depends on

- [Valuation subgroups of Fontaine's unit group](../ring-r-and-b-dr/valuation-subgroups-of-fontaines-unit-group.md)
- [p-adic exponentiation on principal units of Fontaine's ring](../ring-r-and-b-dr/p-adic-exponentiation-on-principal-units-of-fontaines-ring.md), for the $\mathbb{Z}_p$-powers of principal units; the rationalization $\mathbb{Q}_p\otimes_{\mathbb{Z}_p}U_R^1\simeq U_R^+$ behind $\varepsilon^{\mathbb{Q}_p}$ is a step of its Expansion
- [Fontaine's logarithm log[·] on (Frac R)^×](fontaine-logarithm.md)
- [The Iwasawa logarithm on C^×](p-adic-logarithm-on-c.md)
- [The element t = log[ε] of B_dR^+](../ring-r-and-b-dr/the-element-t.md)

## Proof depends on

- [The multiplicative group of the fraction field of Fontaine's ring](../ring-r-and-b-dr/multiplicative-group-of-the-fraction-field-of-fontaines-ring.md), for the description by compatible coordinates
- [Fontaine's logarithm log[·] on (Frac R)^×](fontaine-logarithm.md), for (7.13), (7.14), injectivity on $U_R^1$ (so on $U_R^+$, by uniqueness of $p^m$-th roots), and $\varphi \log[x] = p\log[x]$; and the continuity of $\theta$ on $A_{\mathrm{cris}}$ ([The ring A_cris and its embedding in B_dR^+](a-cris.md)), which gives $\theta(\log[x]) = \log x^{(0)}$ termwise.
- [The Iwasawa logarithm on C^×](p-adic-logarithm-on-c.md), for the surjectivity of $\log$ onto $C$ and its kernel $\mu_{p^\infty}$; $x^{(0)} \in \mu_{p^\infty}$ forces every $x^{(n)} \in \mu_{p^\infty}$, so a $p$-power of $x$ lies in $\varepsilon^{\mathbb{Z}_p}$ ([The element ε of R and the cyclotomic character](../ring-r-and-b-dr/the-element-epsilon.md), [p-adic exponentiation on principal units of Fontaine's ring](../ring-r-and-b-dr/p-adic-exponentiation-on-principal-units-of-fontaines-ring.md)).
- [The element t = log[ε] of B_dR^+](../ring-r-and-b-dr/the-element-t.md), for $\log[\varepsilon^\lambda] = \lambda t$ and $\ker(\theta \colon B_{\mathrm{dR}}^+ \to C) = \operatorname{Fil}^1$, which with the two exact rows give (7.16). Fontaine–Ouyang write the proof as "Clear."

## Expansion

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by Fontaine, *Le corps des périodes p-adiques*, Astérisque 223, Exposé II (locator to be checked).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.1.4, Definition 7.11, Lemma 7.12 with (7.16), and Remark 7.13 (p. 160).
