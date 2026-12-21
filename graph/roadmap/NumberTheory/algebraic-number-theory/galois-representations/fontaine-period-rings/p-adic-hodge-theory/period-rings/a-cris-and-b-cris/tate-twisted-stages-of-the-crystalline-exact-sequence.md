# Tate-twisted stages of the crystalline exact sequence

Let $K$ be a complete discretely valued field of characteristic zero with perfect residue field of characteristic $p>0$. Write $G_K=\operatorname{Gal}(\bar K/K)$ and $t=\log[\varepsilon]$ for the period of a compatible system of primitive $p$-power roots of unity. Let $\varphi$ be the crystalline Frobenius and $\chi$ the $p$-adic cyclotomic character. Let $r,i\in\mathbb Z$ satisfy $r+i\ge 0$. Inside $B_{\mathrm{cris}}$ use the subspaces obtained by multiplying by $t^{-i}$, with their inherited $G_K$-actions. Writing $\mathbb Q_p(r)=\mathbb Q_p t^r$ with action through $\chi^r$, there is an exact sequence of $G_K$-modules

$$
0\longrightarrow\mathbb Q_p(r)\longrightarrow t^{-i}\operatorname{Fil}^{r+i} B_{\mathrm{cris}}^+
\xrightarrow{\,p^{-r}\varphi-1\,} t^{-i}B_{\mathrm{cris}}^+\longrightarrow0,
$$

with inclusion on the left. This is the twist by $\mathbb Q_p(-i)$ of the positive sequence in weight $r+i$.

## Depends on

- [Induced filtration on the crystalline period rings](induced-filtration-on-the-crystalline-period-rings.md)
- [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md)
- [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](frobenius-on-b-cris.md)
- [The element t = log[ε] of B_dR^+](../ring-r-and-b-dr/the-element-t.md)
- [Cyclotomic character and Tate twists](../../../../cyclotomic-character/exists-cyclotomic-character-tate-twists.md)
- [Exact pair of maps and exact sequences of groups](../../../../../../../Algebra/modules/exact-sequence-groups.md), for the underlying additive groups
- [The filtered Frobenius exact sequence for the positive crystalline period ring](filtered-frobenius-sequence-for-b-cris-plus.md), for the sequence being twisted

## Proof depends on

- [The filtered Frobenius exact sequence for the positive crystalline period ring](filtered-frobenius-sequence-for-b-cris-plus.md), in weight $r+i$
- [Cyclotomic character and Tate twists](../../../../cyclotomic-character/exists-cyclotomic-character-tate-twists.md), for the action on the tensor product
- [Nonzero free modules are faithfully flat](../../../../../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/nonzero-free-modules-are-faithfully-flat.md), for the one-dimensional twisting factor
- [Tensoring with a flat module preserves exactness](../../../../../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md)
- [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](frobenius-on-b-cris.md), for $\varphi(t^{-i})=p^{-i}t^{-i}$
- [The element t = log[ε] of B_dR^+](../ring-r-and-b-dr/the-element-t.md), for $g(t^{-i})=\chi(g)^{-i}t^{-i}$

## Sources

- J.-M. Fontaine, [*Le corps des périodes p-adiques*](https://www.numdam.org/item/AST_1994__223__59_0.pdf#page=44), Astérisque 223 (1994), Exposé II, proof of Theorem 5.3.7(iii), p. 101, for the two sequences before and after twisting; part (ii), p. 100, for the arrow before twisting.
- J.-M. Fontaine, [*Le corps des périodes p-adiques*](https://www.numdam.org/item/AST_1994__223__59_0.pdf#page=21), Astérisque 223 (1994), Exposé II, §§2.3.1 and 2.3.4, pp. 78–79, for the commuting actions and $\varphi(t)=pt$; §§1.5.4–1.5.5, pp. 72–73, for the Tate line and twists.
- J.-M. Fontaine and Y. Ouyang, [*Theory of p-adic Galois Representations*](http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf#page=180), book draft of 26 May 2022, §7.2.3, proof of Theorem 7.26(3), p. 170, for the intermediate twist. This draft is a secondary source.
