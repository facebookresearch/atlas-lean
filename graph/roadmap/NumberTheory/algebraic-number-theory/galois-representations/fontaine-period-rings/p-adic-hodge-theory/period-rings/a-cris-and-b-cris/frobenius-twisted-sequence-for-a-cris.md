# The exact sequence for p^{-r}φ − 1 on A_cris

This node is still to be broken down. With $A_{\mathrm{cris}}$, $\varphi$ and $t^{\{r\}}$ as in [The ideals I^[r] of A_cris](ideals-i-r-of-a-cris.md), let $\operatorname{Fil}^r_p A_{\mathrm{cris}} = \{x \in \operatorname{Fil}^r A_{\mathrm{cris}} : \varphi(x) \in p^r A_{\mathrm{cris}}\}$ for $r \in \mathbb{N}$. Then:

1. the sequence $0 \to \mathbb{Z}_p t^{\{r\}} \to \operatorname{Fil}^r_p A_{\mathrm{cris}} \xrightarrow{p^{-r}\varphi - 1} A_{\mathrm{cris}} \to 0$ is exact;
2. if $m$ is the largest integer with $(p-1)m < r$, then $p^m m!\, x \in \operatorname{Fil}^r_p A_{\mathrm{cris}}$ for every $x \in \operatorname{Fil}^r A_{\mathrm{cris}}$.

## Depends on

- [The ideals I^[r] of A_cris](ideals-i-r-of-a-cris.md)

## Proof depends on

- [The torsion-free crystalline and Witt quotients](torsion-free-crystalline-and-witt-quotients.md)
- [The kernel of p^{-r}φ − 1 on the crystalline filtration](kernel-of-twisted-frobenius-on-a-cris.md)
- [The weighted divided-power span in the crystalline filtration](weighted-divided-powers-in-the-crystalline-filtration.md)
- [Surjectivity modulo p on the crystalline divided-power span](surjectivity-mod-p-on-the-crystalline-divided-power-span.md)

## Expansion


The [kernel calculation](kernel-of-twisted-frobenius-on-a-cris.md) identifies the left term of the sequence. The [weighted divided-power span](weighted-divided-powers-in-the-crystalline-filtration.md) $N_r$ lies in the domain, and the [congruence step](surjectivity-mod-p-on-the-crystalline-divided-power-span.md) gives surjectivity on $N_r$ modulo $p$. It remains to lift that congruence by $p$-adic successive approximation and to use $\mathbb Z_p t^{\{r\}}\subseteq N_r$ together with the kernel calculation to identify $N_r$ with the full filtered domain. For the multiplier bound in positive degree, the [quotient comparison](torsion-free-crystalline-and-witt-quotients.md) supplies the decomposition into a Witt-vector term and an $I^{[r]}$ term; the remaining step uses $I^{[r]}\subseteq N_r$ and $\operatorname{Fil}^r W(R)=(q')^r W(R)\subseteq N_r$ for the induced filtration on $W(R)$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.2.3, Propositions 7.24 and 7.25 with proofs (pp. 168–169); item (3) of Proposition 7.25 is printed with "(q − 1)m < r", read here as $(p-1)m < r$, the condition of Proposition 7.24.
