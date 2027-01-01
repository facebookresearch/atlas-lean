# The Lubin–Tate formal group over Z_{p^h} and the eigenspaces P^+_{h,1}

This node is still to be broken down. It covers the Lubin–Tate formal group that Fontaine–Ouyang attach to the uniformizer $p$ of $\mathbb{Z}_q = W(\mathbb{F}_q)$, $q = p^h$, and its use to describe the Frobenius eigenspaces $P_{h,1}^+ = (B_{\mathrm{cris}}^+)^{\varphi^h = p}$, for $K$ a $p$-adic field in the sense of Fontaine–Ouyang with residue field $k$ and $C$ the completion of $\bar K$. With $\mathbb{Q}_q = \mathbb{Z}_q[1/p]$, the logarithm $l_\Gamma(X) = \sum_{n \ge 0} p^{-n} X^{q^n} \in \mathbb{Q}_p[[X]]$ defines the formal group law $\Gamma(X, Y) = l_\Gamma^{-1}(l_\Gamma(X) + l_\Gamma(Y))$, a Lubin–Tate formal group law over $\mathbb{Z}_q$ attached to $p$ with coefficients in $\mathbb{Z}_p$. The node covers the following facts about it, and the map

$$l_h \colon (\mathfrak{m}_R, \oplus_\Gamma) \to P_{h,1}^+, \qquad l_h(x) = \sum_{n \in \mathbb{Z}} p^{-n} [x^{p^{nh}}],$$

where $\mathfrak{m}_R$ carries the group law $x \oplus_\Gamma y = \Gamma(x, y)$ and $x^{p^{m}}$ for $m < 0$ denotes the $p^{-m}$-th root in the perfect ring $R$.

## Depends on

- [Fontaine's ring R and its valuation](ring-r-and-b-dr/the-ring-r.md)
- [Teichmüller expansion of Witt vectors over a perfect ring](ring-r-and-b-dr/witt-vectors-of-a-perfect-ring.md)
- [The Lubin–Tate law for the unramified logarithm](lubin-tate-law-for-the-unramified-logarithm.md), with $A=\mathbb Z_q$, $E=\mathbb Q_q$ and $\ell=l_\Gamma$ for an integer $h\ge1$
- [Frobenius eigenspaces of B_cris^+ and the ring B_e](frobenius-eigenspaces-of-b-cris-plus.md)
- [The ring A_cris and its embedding in B_dR^+](a-cris-and-b-cris/a-cris.md)
- [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](a-cris-and-b-cris/frobenius-on-b-cris.md)

## Proof depends on

- [Integrality from a Frobenius functional equation](integrality-by-the-functional-equation.md), for integrality over $\mathbb Z_p$
- [The bilateral Lubin–Tate period series](bilateral-lubin-tate-period-series.md), for the series on $F=\operatorname{Frac} R$
- [The fraction field of R is algebraically closed](ring-r-and-b-dr/frac-r-is-algebraically-closed.md)
- [Positive analytic periods in the crystalline ring](positive-analytic-periods-in-the-crystalline-ring.md)
- [The Lubin–Tate logarithm on the universal cover](lubin-tate-logarithm-on-the-universal-cover.md)
- [Fontaine's map θ and its surjectivity](ring-r-and-b-dr/fontaine-s-map-theta.md)
- [de Rham representations](../de-rham-representations.md), for the de Rham filtration
- [Injectivity of K ⊗_{K_0} B_cris → B_dR and the Galois invariants of B_cris](a-cris-and-b-cris/k-tensor-b-cris-into-b-dr.md), for crystalline invariants
- [Frobenius maps the elements with all Frobenius iterates in Fil^0 into B_cris^+](a-cris-and-b-cris/frobenius-of-b-cris-zero.md), for the filtration criterion

## Expansion

- Apply the functional equation with $s=1/p$ and $g(X)=X$ over both coefficient rings. Compare laws for different normalized $g$ by substitution of their logarithms, and identify the endomorphisms over $\mathbb Z_q$ by their linear coefficients.
- Pass from the analytic eigenspace to $P_{h,1}^+$ using the intersection of the Frobenius images. Pass the bilateral partial sums through the continuous Frobenius-equivariant inclusion from the positive analytic ring, using the $p^m A_{\mathrm{cris}}$ neighbourhoods of zero on $B_{\mathrm{cris}}^+$. Check the positive-index tail by divided powers in $A_{\mathrm{cris}}$.
- Identify $\operatorname{Hom}_{\mathbb Z_q}(\mathbb Q_q,\Gamma(\mathcal O_C))$ with $\Gamma(R)$ by reduction of compatible division points. Match logarithmic evaluation with $\theta\circ l_h$ and the Tate line with $V_h=P_{h,1}^+\cap\ker\theta$. Relate this to the torsion description and to the argument for nonvanishing using crystalline invariants.
- For $B_e=B_{\mathrm{cris}}^{\varphi=1}$ and $\bar k$ the residue field of $C$, study injectivity of multiplication on $W(\bar k)[1/p]\otimes_{\mathbb Q_p}B_e$. Identify the $\varphi^h$-fixed ring and its filtration-zero part. For a nonzero period in $V_h$, analyze invertibility, the filtration of each Frobenius conjugate and the image of the conjugate product, keeping track of valuations under the field norm.
- Treat the nonpositive degrees and the two-generator expression (7.38) in positive degrees. For $0\ne t_h\in V_h$, distinguish the full fixed ring from its subring of $x$ with $xt_h^d\in B_{\mathrm{cris}}^+$ for some integer $d\ge0$. Check independence of the choice of $t_h$ and the maps and exactness of (7.39) for this subring.

## Sources

- M. Hazewinkel, [*On formal groups. The functional equation lemma and some of its applications*](https://www.numdam.org/article/AST_1979__63__73_0.pdf#page=3), Astérisque 63 (1979), Lemma 2.3, (2.2)–(2.5), p. 74, applied over $\mathbb Z_p$ with $s_1=1/p$, and §5, (5.2)–(5.4), p. 77, for the Lubin–Tate law over $\mathbb Z_q$.
- L. Fargues and J.-M. Fontaine, [*Vector bundles and p-adic Galois representations*](https://webusers.imj-prg.fr/~laurent.fargues/beijingcurve_version_finale.pdf#page=14), AMS/IP Studies in Advanced Mathematics 51, author PDF dated 2011, §4.2, pp. 14–15, (1) and Propositions 4.2.1–4.2.2, for the law, the analytic period series and the comparison with evaluation of the logarithm; §6.1, pp. 22–23, for the crystalline embedding.
- L. Fargues and J.-M. Fontaine, [*Vector bundles on curves and p-adic Hodge theory*](https://webusers.imj-prg.fr/~laurent.fargues/Durham.pdf#page=25), London Mathematical Society Lecture Note Series 415 (2014), author PDF, Theorem 4.6 and the formulas following Remark 4.7, p. 25, for the analytic isomorphism; §5.4, p. 31, for change of Frobenius.
- J.-M. Fontaine and Y. Ouyang, [*Theory of p-adic Galois Representations*](http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf#page=181), book draft of 26 May 2022, §7.3.2, Lemma 7.30, p. 171, Proposition 7.31, Definition 7.32 and Lemmas 7.33–7.34, pp. 172–173, (7.31)–(7.34) and Proposition 7.35 with its proof, pp. 173–175, Definition 7.38 and Proposition 7.39, pp. 175–176. These motivate the remaining comparisons, not a claim of norm surjectivity.
- M. Hazewinkel, *Formal Groups and Applications* (1978), §§2.2 and 8 (not read; unverified), as cited for Lemma 7.34.
- J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Annals of Mathematics 81 (1965), pp. 380–387 (not read; unverified).
- L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*, Astérisque 406 (2018) (not read; unverified).
