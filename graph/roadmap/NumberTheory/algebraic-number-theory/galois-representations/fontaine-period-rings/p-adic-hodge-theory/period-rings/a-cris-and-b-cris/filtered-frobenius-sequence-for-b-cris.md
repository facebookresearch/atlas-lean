# The filtered Frobenius exact sequence for the crystalline period ring

Let $K$ be a complete discretely valued field of characteristic zero with perfect residue field of characteristic $p>0$. Write $G_K=\operatorname{Gal}(\bar K/K)$ and $t=\log[\varepsilon]$ for the period of a compatible system of primitive $p$-power roots of unity. Let $\varphi$ be the crystalline Frobenius and $\chi$ the $p$-adic cyclotomic character. For every $r\in\mathbb Z$ let $\mathbb Q_p(r)=\mathbb Q_p t^r$, with action through $\chi^r$. With the filtration induced from $B_{\mathrm{dR}}$ and the first arrow after $0$ given by inclusion, the following sequence of $G_K$-modules is exact:

$$
0\longrightarrow\mathbb Q_p(r)\longrightarrow\operatorname{Fil}^r B_{\mathrm{cris}}
\xrightarrow{\,p^{-r}\varphi-1\,}B_{\mathrm{cris}}\longrightarrow0.
$$

In weight zero its kernel statement is

$$
\{x\in\operatorname{Fil}^0 B_{\mathrm{cris}}:\varphi(x)=x\}=\mathbb Q_p.
$$

## Depends on

- [Induced filtration on the crystalline period rings](induced-filtration-on-the-crystalline-period-rings.md)
- [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md)
- [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](frobenius-on-b-cris.md)
- [The element t = log[ε] of B_dR^+](../ring-r-and-b-dr/the-element-t.md)
- [Cyclotomic character and Tate twists](../../../../cyclotomic-character/exists-cyclotomic-character-tate-twists.md)
- [Exact pair of maps and exact sequences of groups](../../../../../../../Algebra/modules/exact-sequence-groups.md), for the underlying additive groups

## Proof depends on

- [Tate-twisted stages of the crystalline exact sequence](tate-twisted-stages-of-the-crystalline-exact-sequence.md), for the common kernel and surjectivity at each stage with $i\ge\max(0,-r)$
- [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md), for the union of $t^{-i}B_{\mathrm{cris}}^+$ as $i$ increases
- [Induced filtration on the crystalline period rings](induced-filtration-on-the-crystalline-period-rings.md), for the intersection of $\operatorname{Fil}^r B_{\mathrm{cris}}$ with each $t^{-i}B_{\mathrm{cris}}^+$
- [The element t = log[ε] of B_dR^+](../ring-r-and-b-dr/the-element-t.md), for the shift of the de Rham filtration under multiplication by $t^i$
- [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](frobenius-on-b-cris.md), for the action on the localization

## Sources

- J.-M. Fontaine, [*Le corps des périodes p-adiques*](https://www.numdam.org/item/AST_1994__223__59_0.pdf#page=43), Astérisque 223 (1994), Exposé II, Theorem 5.3.7(iii), p. 100, and proof, p. 101, for the sequence in every integral weight and passage from the twisted stages.
- J.-M. Fontaine, [*Le corps des périodes p-adiques*](https://www.numdam.org/item/AST_1994__223__59_0.pdf#page=21), Astérisque 223 (1994), Exposé II, §§2.3.1 and 2.3.4, pp. 78–79, for the commuting actions and $\varphi(t)=pt$; §§1.5.4–1.5.5, pp. 72–73, for the Tate line and twists.
- O. Brinon and B. Conrad, [*CMI Summer School Notes on p-adic Hodge Theory*](https://math.stanford.edu/~conrad/papers/notes.pdf#page=134), preliminary version of 24 June 2009, Theorem 9.1.10, p. 134, for the weight-zero kernel only.
- J.-M. Fontaine and Y. Ouyang, [*Theory of p-adic Galois Representations*](http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf#page=179), book draft of 26 May 2022, §7.2.3, Theorem 7.26(3), p. 169, and proof, p. 170, for the localized sequence. This draft is a secondary source.
