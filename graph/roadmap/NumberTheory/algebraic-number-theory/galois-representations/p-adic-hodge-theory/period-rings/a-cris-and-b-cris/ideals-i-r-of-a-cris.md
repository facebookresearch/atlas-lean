# The ideals I^[r] of A_cris

This node is still to be broken down. Let $A_{\mathrm{cris}} \subset B_{\mathrm{dR}}^+$ with Frobenius $\varphi$ be as in [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](frobenius-on-b-cris.md), $\operatorname{Fil}^r A_{\mathrm{cris}} = A_{\mathrm{cris}} \cap \operatorname{Fil}^r B_{\mathrm{dR}}$, and for $r \in \mathbb{N}$ let $I^{[r]} = \{a \in A_{\mathrm{cris}} : \varphi^n(a) \in \operatorname{Fil}^r A_{\mathrm{cris}} \text{ for all } n \in \mathbb{N}\}$. For $n \in \mathbb{N}$ write $n = r_n + (p-1)q_n$ with $0 \le r_n < p-1$ and put $t^{\{n\}} = t^{r_n}\gamma_{q_n}(t^{p-1}/p) = (p^{q_n} q_n!)^{-1} t^n \in A_{\mathrm{cris}}$. Then for $r \ge 1$, $I^{[r]}$ is a divided power ideal of $A_{\mathrm{cris}}$, and it is the set of sums $\sum_{s \ge r} a_s t^{\{s\}}$ with $a_s \in W(R)$, $a_s \to 0$ $p$-adically.

## Depends on

- [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](frobenius-on-b-cris.md)
- [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md)

## Expansion

A good expansion states and links:

- the element $\tau = ([\varepsilon] - 1)/([\varepsilon^{1/p}] - 1)$, a generator of $\ker \theta$ (7.19), and Proposition 7.18 with Lemma 7.19 of Fontaine–Ouyang: $I^{[r]}W(R) = \pi^r W(R)$ for $\pi = [\varepsilon] - 1$, with the criterion $v(\bar a) = rp/(p-1)$ for generators;
- the rings $\Lambda_\varepsilon$, $\mathcal{O}_\varepsilon = W[[\pi]]$, $\mathcal{O}$, $\Lambda$ and the element $\pi_0$ of (7.21)–(7.25), and Lemma 7.20;
- Proposition 7.21 ($\pi_0$ generates $I^{[p-1]}W(R)$, resp. $I^{[2]}W(R)$ for $p = 2$; $\varphi(\pi_0) = u\pi_0 (p + \pi_0)^{p-1}$);
- Theorem 7.22, $A_{\mathrm{cris}} \cong W(R) \hat\otimes_{\mathcal{O}} \Lambda$, including the description of $A_{\mathrm{cris}}/p$ as the divided power envelope of $R$ relative to $(\bar q')$, free over $R/\bar q'^p$ on the $\gamma_{pm}(q')$, which Fontaine–Ouyang assert without proof;
- $t = \pi \cdot(\text{unit})$ in $A_{\mathrm{cris}}$, and the induction of Proposition 7.23 using $t^{r-1} \in \operatorname{Fil}^{r-1} \setminus \operatorname{Fil}^r$.

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by Fontaine, *Le corps des périodes p-adiques*, Astérisque 223, Exposé II (locator to be checked), of which no readable copy is written on main.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.2, Definition 7.17 (p. 162); §7.2.1, (7.19), Proposition 7.18, Lemma 7.19 (pp. 163–164); §7.2.2, (7.21)–(7.25), Lemma 7.20, Proposition 7.21, Theorem 7.22 (pp. 165–167); §7.2.3, Proposition 7.23 (p. 167).
