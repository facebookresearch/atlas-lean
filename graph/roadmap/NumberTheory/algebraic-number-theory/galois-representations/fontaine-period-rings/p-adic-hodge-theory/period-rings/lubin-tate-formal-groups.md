# The Lubin–Tate formal group over Z_{p^h} and the eigenspaces P^+_{h,1}

This node is still to be broken down. It covers the Lubin–Tate formal group that Fontaine–Ouyang attach to the uniformizer $p$ of $\mathbb{Z}_q = W(\mathbb{F}_q)$, $q = p^h$, and its use to describe the Frobenius eigenspaces $P_{h,1}^+ = (B_{\mathrm{cris}}^+)^{\varphi^h = p}$, for $K$ a $p$-adic field in the sense of Fontaine–Ouyang with residue field $k$ and $C$ the completion of $\bar K$. With $\mathbb{Q}_q = \mathbb{Z}_q[1/p]$, the logarithm $l_\Gamma(X) = \sum_{n \ge 0} p^{-n} X^{q^n} \in \mathbb{Q}_p[[X]]$ defines the formal group law $\Gamma(X, Y) = l_\Gamma^{-1}(l_\Gamma(X) + l_\Gamma(Y))$, a Lubin–Tate formal group law over $\mathbb{Z}_q$ attached to $p$ with coefficients in $\mathbb{Z}_p$. The node covers the following facts about it, and the map

$$l_h \colon (\mathfrak{m}_R, \oplus_\Gamma) \to P_{h,1}^+, \qquad l_h(x) = \sum_{n \in \mathbb{Z}} p^{-n} [x^{p^{nh}}],$$

where $\mathfrak{m}_R$ carries the group law $x \oplus_\Gamma y = \Gamma(x, y)$ and $x^{p^{m}}$ for $m < 0$ denotes the $p^{-m}$-th root in the perfect ring $R$.

## Depends on

- [Frobenius eigenspaces of B_cris^+ and the ring B_e](frobenius-eigenspaces-of-b-cris-plus.md), for $P_{h,d}^+$
- [Fontaine's ring R and its valuation](ring-r-and-b-dr/the-ring-r.md), for $R$, $\mathfrak{m}_R$ and $\theta$
- [The ring A_cris and its embedding in B_dR^+](a-cris-and-b-cris/a-cris.md), for $A_{\mathrm{cris}}$ and $B_{\mathrm{cris}}^+$
- [One-dimensional formal group laws](../../../../../../RingTheory/formal-power-series/formal-group-laws-and-cartier-modules/formal-group-law.md), for $\Gamma$
- [Commutativity of a formal group law](../../../../../../RingTheory/formal-power-series/formal-group-laws-and-cartier-modules/commutative-formal-group-law.md), for the commutativity of $\Gamma$

## Expansion

A good expansion states and links:

- Hazewinkel's functional-equation lemma: for $A \subseteq K$, an ideal $I \ni p$, $q$ a power of $p$, $s \in K$ with $sI \subseteq A$ and $g(X) = \sum_{i \ge 1} b_i X^i \in A[[X]]$ with $b_1 = 1$, the solution $f_g$ of $f_g(X) = g(X) + s f_g(X^q)$ gives a one-dimensional commutative formal group law $f_g^{-1}(f_g(X) + f_g(Y))$ over $A$; for another such $\tilde g$, $f_{\tilde g}^{-1} f_g(X) \in A[[X]]$ is an isomorphism; and over the ring of integers of a local field with $q$ the residue cardinality, $I$ the maximal ideal and $s = \pi$ a uniformizer, it is a Lubin–Tate formal group law attached to $\pi$ (Fontaine–Ouyang, Lemma 7.34, p. 172, which they attribute to Hazewinkel, *Formal groups and applications*, 1978, §2.2 and §8); applied with $q = p^h$, $A = \mathbb{Z}_q$, $I = p\mathbb{Z}_q$, $s = p$, $g(X) = X$ ((7.31)–(7.32))
- the Lubin–Tate facts Fontaine–Ouyang use without proof ("By the theory of Lubin-Tate formal groups"): $a \mapsto [a]_\Gamma(X) = l_\Gamma^{-1}(a\, l_\Gamma(X))$ is an isomorphism $\mathbb{Z}_q \cong \operatorname{End}(\Gamma)$, and $\Gamma_{\mathrm{tor}}(\mathcal{O}_C) \cong \mathbb{Q}_q/\mathbb{Z}_q$ (p. 173 and proof of Proposition 7.35)
- the exact sequence $0 \to \Gamma_{\mathrm{tor}}(\mathcal{O}_C) \to \Gamma(\mathcal{O}_C) \xrightarrow{l_\Gamma} C \to 0$, with $\Gamma(\mathcal{O}_C) = \mathfrak{m}_C$ (surjectivity by Newton polygons), and the identification of $V(\Gamma) = \operatorname{Hom}_{\mathbb{Z}_q}(\mathbb{Q}_q, \Gamma(\mathcal{O}_C))$ with $\mathfrak{m}_R$, under which $V(\Gamma) \to C$ becomes $\theta \circ l_h$ (proof of Proposition 7.35)
- Proposition 7.35 (1): $l_h$ is well defined and an isomorphism of groups onto $P_{h,1}^+$; it uses the divided powers in $A_{\mathrm{cris}}$ for the convergence of the series, $B_{\mathrm{cris}}^{G_K} = K_0$ ([crystalline representations](../crystalline-representations.md)) and $C^{G_K} \ne 0$ to see that $V_h \ne 0$, and Lemma 7.33
- Lemma 7.33: with $V_h = P_{h,1}^+ \cap \operatorname{Fil}^1 B_{\mathrm{dR}}$, if $V_h \ne 0$ then $V_h$ is a one-dimensional $\mathbb{Q}_{p^h}$-vector space and $x \mapsto x\varphi(x)\cdots\varphi^{h-1}(x)$ maps $V_h$ onto $V_1 = \mathbb{Q}_p t$; it uses the surjectivity of the norm $\mathbb{Q}_{p^h}^\times \to \mathbb{Q}_p^\times$, Theorem 7.26 (1) ([Frobenius maps the elements with all Frobenius iterates in Fil^0 into B_cris^+](a-cris-and-b-cris/frobenius-of-b-cris-zero.md)) and $(B_{\mathrm{cris}}^+)^{\varphi^h = 1} = \mathbb{Q}_{p^h}$
- Proposition 7.31: $\mathbb{Q}_{p^h} \otimes_{\mathbb{Q}_p} B_e \cong {}^h B_e$ and $\operatorname{Fil}^0\, {}^h B_e = \mathbb{Q}_{p^h}$, with Lemma 7.30 ($P_0 \otimes_{\mathbb{Q}_p} B_e \to B_{\mathrm{cris}}$ is injective), which Lemma 7.33 uses
- Proposition 7.39, the analogue of Theorem 7.28 for $P_{h,d}^+$ and the fundamental exact sequence (7.39) of $B_{e,h}$ (Definition 7.38), proved "by the same method"

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*, Astérisque 406 (2018) (locator to be checked), and J. Lubin and J. Tate, Ann. of Math. 81 (1965), 380–387.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.3.2, Lemma 7.30, p. 171; Proposition 7.31, Definition 7.32, Lemma 7.33, Lemma 7.34, p. 172; (7.31)–(7.32), Proposition 7.35 and its proof, pp. 173–175; Definition 7.38, Proposition 7.39, pp. 175–176.
