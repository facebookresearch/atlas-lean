# The filtered Frobenius exact sequence for the positive crystalline period ring

Let $K$ be a complete discretely valued field of characteristic zero with perfect residue field of characteristic $p>0$. Write $G_K=\operatorname{Gal}(\bar K/K)$ and $t=\log[\varepsilon]$ for the period of a compatible system of primitive $p$-power roots of unity. Let $\varphi$ be the crystalline Frobenius and $\chi$ the $p$-adic cyclotomic character. For each integer $r\ge 0$ put $\mathbb Q_p(r)=\mathbb Q_p t^r$, with action through $\chi^r$. With the filtration induced from $B_{\mathrm{dR}}$ and the first arrow after $0$ given by inclusion, the following sequence of $G_K$-modules is exact:

$$
0\longrightarrow\mathbb Q_p(r)\longrightarrow\operatorname{Fil}^r B_{\mathrm{cris}}^+
\xrightarrow{\,p^{-r}\varphi-1\,}B_{\mathrm{cris}}^+\longrightarrow0.
$$

## Depends on

- [Induced filtration on the crystalline period rings](induced-filtration-on-the-crystalline-period-rings.md)
- [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md)
- [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](frobenius-on-b-cris.md)
- [The element t = log[ε] of B_dR^+](../ring-r-and-b-dr/the-element-t.md)
- [Cyclotomic character and Tate twists](../../../../cyclotomic-character/exists-cyclotomic-character-tate-twists.md)
- [Exact pair of maps and exact sequences of groups](../../../../../../../Algebra/modules/exact-sequence-groups.md), for the underlying additive groups

## Proof depends on

- [The exact sequence for p^{-r}φ − 1 on A_cris](frobenius-twisted-sequence-for-a-cris.md), item 1 on $\operatorname{Fil}^r_p A_{\mathrm{cris}}$, including $r=0$
- [The ideals I^[r] of A_cris](ideals-i-r-of-a-cris.md), for the normalization of $t^{\{r\}}$
- [The ring A_cris and its embedding in B_dR^+](a-cris.md), for $B_{\mathrm{cris}}^+=A_{\mathrm{cris}}[1/p]$
- [Induced filtration on the crystalline period rings](induced-filtration-on-the-crystalline-period-rings.md), for clearing denominators in the filtered domain
- [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](frobenius-on-b-cris.md), for equivariance and the Frobenius condition on integral lifts
- [The element t = log[ε] of B_dR^+](../ring-r-and-b-dr/the-element-t.md), for the Galois action on the kernel

## Sources

- J.-M. Fontaine, [*Le corps des périodes p-adiques*](https://www.numdam.org/item/AST_1994__223__59_0.pdf#page=43), Astérisque 223 (1994), Exposé II, Theorem 5.3.7(ii), p. 100, and proof, p. 101. The integral input is Proposition 5.3.6(i), pp. 99–100, with $t^{\{r\}}$ as in §5.2.3, p. 92.
- J.-M. Fontaine, [*Le corps des périodes p-adiques*](https://www.numdam.org/item/AST_1994__223__59_0.pdf#page=21), Astérisque 223 (1994), Exposé II, §§2.3.1 and 2.3.4, pp. 78–79, for the commuting actions and $\varphi(t)=pt$; §§1.5.4–1.5.5, pp. 72–73, for the Tate line and twists.
- J.-M. Fontaine and Y. Ouyang, [*Theory of p-adic Galois Representations*](http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf#page=179), book draft of 26 May 2022, §7.2.3, Theorem 7.26(2), p. 169, and proof, p. 170, for the positive sequence and the reference to Proposition 7.25(1), p. 168. This draft is a secondary source.
