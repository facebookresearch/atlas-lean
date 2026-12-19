# The ideals I^[r] of A_cris

This node is still to be broken down. Let $A_{\mathrm{cris}} \subset B_{\mathrm{dR}}^+$ with Frobenius $\varphi$ be as in [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](frobenius-on-b-cris.md), $\operatorname{Fil}^r A_{\mathrm{cris}} = A_{\mathrm{cris}} \cap \operatorname{Fil}^r B_{\mathrm{dR}}$, and for $r \in \mathbb{N}$ let $I^{[r]} = \{a \in A_{\mathrm{cris}} : \varphi^n(a) \in \operatorname{Fil}^r A_{\mathrm{cris}} \text{ for all } n \in \mathbb{N}\}$. For $n \in \mathbb{N}$ write $n = r_n + (p-1)q_n$ with $0 \le r_n < p-1$ and put $t^{\{n\}} = t^{r_n}\gamma_{q_n}(t^{p-1}/p) = (p^{q_n} q_n!)^{-1} t^n \in A_{\mathrm{cris}}$. Then for $r \ge 1$, $I^{[r]}$ is a divided power ideal of $A_{\mathrm{cris}}$, and it is the set of sums $\sum_{s \ge r} a_s t^{\{s\}}$ with $a_s \in W(R)$, $a_s \to 0$ $p$-adically.

## Depends on

- [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](frobenius-on-b-cris.md)
- [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md)

## Proof depends on

- [The Frobenius filtration ideals of the Witt ring](frobenius-filtration-ideals-of-witt-ring.md)
- [The cyclotomic logarithm is a unit multiple of its parameter](cyclotomic-logarithm-unit-multiple.md)
- [The completed tensor product presentation of A_cris at odd primes](completed-tensor-product-a-cris-odd-primes.md)

## Expansion

The Witt-ring calculation identifies the ideal containing the coefficient singled out by the induction in Proposition 7.23, and the unit comparison allows the cyclotomic parameter to be replaced by $t$. The odd-prime invariant rings and completed tensor product presentation supply the coefficient rings for the series expansion. The remaining steps are the kernel generator in (7.19), the generator and Frobenius formulas of Proposition 7.21, the reduction-modulo-$p$ basis calculation of Theorem 7.22, the separate constructions for $p=2$, and the divided-power closure and filtration induction of Proposition 7.23.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.2, Definition 7.17 (p. 162); §7.2.1, (7.19), Proposition 7.18, Lemma 7.19 (pp. 163–164); §7.2.2, (7.21)–(7.25), Lemma 7.20, Proposition 7.21, Theorem 7.22 (pp. 165–167); §7.2.3, Proposition 7.23 (p. 167).
