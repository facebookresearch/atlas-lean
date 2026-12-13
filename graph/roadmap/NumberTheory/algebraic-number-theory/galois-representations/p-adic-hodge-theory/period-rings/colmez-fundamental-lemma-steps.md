# Steps of the proof of Colmez's Fundamental Lemma

This node is still to be broken down. It covers the technical preparation that Fontaine–Ouyang give for the proof of [Colmez's Fundamental Lemma](colmez-fundamental-lemma.md): surjectivity and kernel-dimension statements for $\mathbb{Q}_p$-linear maps $(P_{h,1}^+)^n \to C^m$ built from $\theta$ and powers of $\varphi$, for $K$ a $p$-adic field in the sense of Fontaine–Ouyang, $C$ the completion of $\bar K$, $h \ge 1$ and $P_{h,1}^+ = (B_{\mathrm{cris}}^+)^{\varphi^h = p}$. All of them are proved through the isomorphism $l_h \colon \mathfrak{m}_R \to P_{h,1}^+$ and Newton polygons over $\mathcal{O}_C$.

## Depends on

- [Frobenius eigenspaces of B_cris^+ and the ring B_e](frobenius-eigenspaces-of-b-cris-plus.md), for $P_{h,1}^+$
- [The Lubin–Tate formal group over Z_{p^h} and the eigenspaces P^+_{h,1}](lubin-tate-formal-groups.md), for $l_h$

## Expansion

A good expansion states and links:

- Proposition 7.42: for $\mu_0, \dots, \mu_{h-1} \in C$ not all zero, $\delta \colon P_{h,1}^+ \to C$, $\delta(x) = \sum_{i=0}^{h-1} \mu_i \theta(\varphi^i x)$, is onto and $\dim_{\mathbb{Q}_p} \operatorname{Ker} \delta = h$; the proof uses the bijectivity of $l_h$ (Proposition 7.35 (1)) and a Newton-polygon recursion, and Remark 7.43 gives a shorter proof through Lemma 7.34 when the $\mu_i$ are integral with $\mu_0$ a unit
- Proposition 7.44: for $\lambda_1, \dots, \lambda_h \in \mathcal{O}_C$ whose images modulo $\mathfrak{m}_C$ are linearly independent over $\mathbb{F}_p$, $\eta \colon (P_{h,1}^+)^h \to C^h$, $(x_i) \mapsto (\sum_i \lambda_i \theta(\varphi^r(x_i)))_{0 \le r \le h-1}$, is surjective with kernel a $\mathbb{Q}_{p^h}$-vector space of dimension $h$; the proof uses the action of the division algebra $H$ generated over $\mathbb{Q}_{p^h}$ by $\vartheta$ with $\vartheta^h = p$, $\vartheta x = \varphi(x)\vartheta$, and its maximal order, reducing to a statement modulo $\vartheta$, with Lemma 7.45
- Lemma 7.45 (Moore determinant): over an integral domain of characteristic $p$, $\det(X_i^{p^j})_{0 \le i,j \le n-1} = \prod_{a \in I} \sum_i a_i X_i$, with $I \subset \mathbb{F}_p^n \setminus \{0\}$ the vectors whose first nonzero entry is $1$
- Proposition 7.46: the conclusion of Proposition 7.44 for $\lambda_1, \dots, \lambda_h \in C$ linearly independent over $\mathbb{Q}_p$; the proof reduces to Proposition 7.44 when all $\lambda_i$ have the same valuation (the case $s = 1$), and otherwise uses Lemma 7.47 (valuation inequalities (7.53)–(7.56), "by direct calculation") and Lemma 7.48 (for $M_0, M_2 \in M_n(\mathfrak{m}_R)$ with $\det M_0 \ne 0$, the system $X^{(q)} = M_0 X + M_2 X^{(q^2)} + b$ has $q^n$ solutions in $R^n$)
- Corollary 7.49: for $\lambda_1, \dots, \lambda_h \in C$ linearly independent over $\mathbb{Q}_p$ there are $a_1, \dots, a_h \in P_{h,1}^+$ with $\sum_i \lambda_i \theta(\varphi^j(a_i)) = 0$ for $0 \le j \le h-1$ and $\det(\varphi^{i-1}(a_j))_{i,j} \ne 0$, obtained from a generator of the one-dimensional $H$-module $\operatorname{Ker} \eta$ of Proposition 7.46

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by P. Colmez and J.-M. Fontaine, "Construction des représentations p-adiques semi-stables", Invent. Math. 140 (2000), 1–43 (locator to be checked), of which no readable copy is written on main.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.4.2, Proposition 7.42 and proof, pp. 177–180; Remark 7.43 and Proposition 7.44, p. 180, its proof pp. 181–184; Lemma 7.45, p. 182; Proposition 7.46 and Lemma 7.47, p. 184; Lemma 7.48, p. 185; proof of Proposition 7.46, pp. 186–188; Corollary 7.49, p. 188. Fontaine–Ouyang state that the proofs of Propositions 7.42, 7.44 and 7.46 contain many ideas from J. Plût's thesis (2009).
