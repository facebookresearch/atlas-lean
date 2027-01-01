# B_e is an almost Euclidean, hence principal ideal, domain

An **almost Euclidean domain** is an integral domain $B$ with a map $\deg \colon B \to \mathbb{N} \cup \{-\infty\}$ (an almost Euclidean stathme) such that (i) $\deg(ab) \ge \deg(a) + \deg(b)$, and $\deg(a) = -\infty$ if and only if $a = 0$; (ii) for $a, b \in B$ with $a \ne 0$ there are $q, r \in B$ with $b = qa + r$ and $\deg(r) \le \deg(a)$; (iii) if $\deg(a) = \deg(b) \ne -\infty$, then either $b = ax$ for some $x \in B$, or there are $x, y \in B$ with $-\infty < \deg(ax + by) < \deg(a)$. Every almost Euclidean domain is a principal ideal domain.

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, $B_e = B_{\mathrm{cris}}^{\varphi = 1}$, a subring of the field $B_{\mathrm{dR}}$, and for $x \in B_e$ let

$$\deg_\infty(x) = \min\{d \in \mathbb{Z} : t^d x \in P_{1,d}^+\}, \qquad \deg_\infty(0) = -\infty,$$

so that $\deg_\infty(x) = -v_{\mathrm{dR}}(x)$ for the valuation $v_{\mathrm{dR}}$ of $B_{\mathrm{dR}}$, and $\deg_\infty(x) \ge 0$ for $x \ne 0$. Then $\deg_\infty$ is an almost Euclidean stathme on $B_e$, and in (iii) the elements $x, y$ can be chosen with $\deg_\infty(x), \deg_\infty(y) \le 1$. Hence $B_e$ is a principal ideal domain.

## Depends on

- [Commutative ring with identity](../../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) and [domain](../../../../../../Algebra/rings-and-fields/domain.md), for the integral domain $B$
- [Principal ideal ring and principal ideal domain](../../../../../../RingTheory/factorization-domains/principal-ideal-ring.md)
- [Frobenius eigenspaces of B_cris^+ and the ring B_e](frobenius-eigenspaces-of-b-cris-plus.md), for $B_e$ and $P_{1,d}^+$
- [de Rham representations](../de-rham-representations.md), for $t$ and the valuation of $B_{\mathrm{dR}}$

## Proof depends on

- [Frobenius on the crystalline period rings](a-cris-and-b-cris/frobenius-on-b-cris.md), for $\varphi(t)=pt$
- [Frobenius on elements whose iterates lie in filtration zero](a-cris-and-b-cris/frobenius-of-b-cris-zero.md), for the inclusion in $B_{\mathrm{cris}}^+$ after one iterate if $p\ne 2$ and two if $p=2$
- [Frobenius eigenspaces of B_cris^+ and the ring B_e](frobenius-eigenspaces-of-b-cris-plus.md), for $P_{1,d}^+ = 0$ for $d < 0$ (so $\deg_\infty \ge 0$), the identity $\deg_\infty = -v_{\mathrm{dR}}$ that its proof gives (Remark 7.29), hence (i) with equality, and $\theta(P_{1,d}^+) = C$ for $d \ge 1$, which gives (ii): for $\deg a = r < s = \deg b$, choose $q_0 \in P_{1,s-r}^+$ with $\theta(q_0) = \theta(t^s b)/\theta(t^r a)$ and $q = t^{r-s} q_0$
- [Colmez's Fundamental Lemma](colmez-fundamental-lemma.md) with $h = 2$, $b_1 = t^d x$, $b_2 = t^d y$ in $B_2$, which gives $u_1, u_2 \in U$ with $t^d x\, u_1/t + t^d y\, u_2/t \in \operatorname{Fil}^1 B_{\mathrm{dR}}$, hence $\deg_\infty(x u_1/t + y u_2/t) < d$ with $u_1/t, u_2/t \in B_e$ of degree $\le 1$ (condition (iii) in the strengthened form); the source's proof leaves implicit the nonvanishing of $x u_1/t + y u_2/t$, or the alternative $y = xz$, that (iii) requires
- the proof of Proposition 7.51 (the generator of a nonzero ideal is an element of minimal degree), which is elementary
- [Dedekind–Hasse criterion for principal ideal domains](../../../../../../RingTheory/factorization-domains/dedekind-hasse-criterion.md), for an alternative proof of Proposition 7.51 (every almost Euclidean domain is a principal ideal domain)

## Expansion

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*, Astérisque 406 (2018) (locator to be checked).

In (iii) the missing nonvanishing assertion is the following: if $a,b\in B_e$ have the same finite degree $d$ and $a\nmid b$, there must exist $u,v\in P_{1,1}^+$ such that

$$
0\ne t^d(au+bv)\in\operatorname{Fil}^2 B_{\mathrm{dR}}.
$$

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.3.1, Remark 7.29 ((7.29), $\deg_\infty = -v_{\mathrm{dR}}$), p. 171; §7.4.4, Definition 7.50, Proposition 7.51 and proof, Definition 7.52, Theorem 7.53 and proof, pp. 190–191; Remark 7.54, p. 192.
