# The exact sequences 0 → Q_p(r) → Fil^r B_cris → B_cris → 0

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, $B_{\mathrm{cris}}^+ \subset B_{\mathrm{cris}} \subset B_{\mathrm{dR}}$ as in [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md) with Frobenius $\varphi$ ([The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](frobenius-on-b-cris.md)), $\operatorname{Fil}^r B = B \cap \operatorname{Fil}^r B_{\mathrm{dR}}$ for $B \in \{B_{\mathrm{cris}}^+, B_{\mathrm{cris}}\}$, and $\mathbb{Q}_p(r) = \mathbb{Q}_p t^r$, on which $G_K$ acts through $\chi^r$ ([The element t = log[ε] of B_dR^+](../ring-r-and-b-dr/the-element-t.md)). Then:

1. for every $r \in \mathbb{N}$ the sequence $0 \to \mathbb{Q}_p(r) \to \operatorname{Fil}^r B_{\mathrm{cris}}^+ \xrightarrow{p^{-r}\varphi - 1} B_{\mathrm{cris}}^+ \to 0$ is exact;
2. for every $r \in \mathbb{Z}$ the sequence $0 \to \mathbb{Q}_p(r) \to \operatorname{Fil}^r B_{\mathrm{cris}} \xrightarrow{p^{-r}\varphi - 1} B_{\mathrm{cris}} \to 0$ is exact.

All maps are $G_K$-equivariant. For $r = 0$, (2) gives $\{x \in \operatorname{Fil}^0 B_{\mathrm{cris}} : \varphi x = x\} = \mathbb{Q}_p$.

## Depends on

- [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md)
- [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](frobenius-on-b-cris.md)
- [The element t = log[ε] of B_dR^+](../ring-r-and-b-dr/the-element-t.md)
- [Cyclotomic character and Tate twists](../../../cyclotomic-character-and-tate-twists.md)

## Proof depends on

- [The exact sequence for p^{-r}φ − 1 on A_cris](frobenius-twisted-sequence-for-a-cris.md), for (1). As $B_{\mathrm{cris}}^+ = A_{\mathrm{cris}}[1/p]$: if $x \in \operatorname{Fil}^r B^+_{\mathrm{cris}}$ with $\varphi x = p^r x$, some $p^N x$ lies in $\operatorname{Fil}^r_p A_{\mathrm{cris}}$ and in the kernel, so in $\mathbb{Z}_p t^{\{r\}}$; and $t^{\{r\}} \in \mathbb{Q}_p^\times t^r$. Surjectivity follows by scaling $a \in B^+_{\mathrm{cris}}$ into $A_{\mathrm{cris}}$. Fontaine–Ouyang write "follows directly from Proposition 7.25".
- [The element t = log[ε] of B_dR^+](../ring-r-and-b-dr/the-element-t.md) and [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](frobenius-on-b-cris.md), for (2). Multiplication by $t^{-i}$ maps $\operatorname{Fil}^{r+i} B^+_{\mathrm{cris}}$ onto $\operatorname{Fil}^r B_{\mathrm{cris}} \cap t^{-i} B^+_{\mathrm{cris}}$ (as $\operatorname{Fil}^j B_{\mathrm{dR}} = t^j B_{\mathrm{dR}}^+$) and intertwines $p^{-r-i}\varphi - 1$ with $p^{-r}\varphi - 1$ (as $\varphi(t) = pt$). Apply (1) for $r + i \ge 0$, twisted by $\mathbb{Q}_p(-i)$, and take the union over $i$, since $B_{\mathrm{cris}} = \bigcup_i t^{-i} B^+_{\mathrm{cris}}$ ([The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md)).

## Expansion

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by Fontaine, *Le corps des périodes p-adiques*, Astérisque 223, Exposé II, 5.3.7 (as cited by Brinon–Conrad, Theorem 9.1.10, p. 134, for the case $r = 0$ of (2)), of which no readable copy is written on main.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.2.3, Theorem 7.26 (2)–(3) (p. 169) and the proofs of (2) and (3) (p. 170).
