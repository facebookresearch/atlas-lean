# Lubin–Tate elements in B_cris^+

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang with residue field $k$, $C$ the completion of $\bar K$, $\theta \colon B_{\mathrm{dR}}^+ \to C$, $t = \log[\varepsilon]$, and for $h \ge 1$ let $\mathbb{Q}_{p^h} = W(\mathbb{F}_{p^h})[1/p]$ and

$$V_h = \{x \in B_{\mathrm{cris}}^+ : \varphi^h(x) = px, \ \theta(x) = 0\} = P_{h,1}^+ \cap \operatorname{Fil}^1 B_{\mathrm{dR}}.$$

Then $V_h$ is a one-dimensional $\mathbb{Q}_{p^h}$-vector space, stable under $G_K$ (a one-dimensional $\mathbb{Q}_{p^h}$-representation of $G_K$), the sequence $0 \to V_h \to P_{h,1}^+ \xrightarrow{\theta} C \to 0$ is exact, and $\theta(P_{h,d}^+) = C$ for every $d \ge 1$. For $r \ge 1$ the map $V_{hr} \to V_h$, $x \mapsto x \varphi^h(x) \cdots \varphi^{h(r-1)}(x)$, is onto. A system of **Lubin–Tate elements** is a family $(t_h)_{h \ge 0}$ in $B_{\mathrm{cris}}^+$ with $V_h = \mathbb{Q}_{p^h} t_h$ for $h \ge 1$ and

1. $\varphi^h(t_h) = p t_h$ and $\theta(t_h) = 0$ for $h \ge 1$;
2. $t_0 = 1$ and $t_1 = t$;
3. $t_{hr}\, \varphi^h(t_{hr}) \cdots \varphi^{h(r-1)}(t_{hr}) = t_h$ for all $h, r \ge 1$.

Such systems exist, and any such system satisfies: $t_h$ is invertible in $B_{\mathrm{cris}}$; for $h \ge 2$, $t_h \in \operatorname{Fil}^1 B_{\mathrm{dR}} \setminus \operatorname{Fil}^2 B_{\mathrm{dR}}$ is a uniformizer of $B_{\mathrm{dR}}^+$ and $\varphi^n(t_h) \in \operatorname{Fil}^0 B_{\mathrm{dR}} \setminus \operatorname{Fil}^1 B_{\mathrm{dR}}$ for $1 \le n \le h - 1$; and for every $d \in \mathbb{Z}$, $P_{h,d} = {}^h B_e\, t_h^d$ is a free ${}^h B_e$-module of rank $1$.

## Depends on

- [Frobenius eigenspaces of B_cris^+ and the ring B_e](frobenius-eigenspaces-of-b-cris-plus.md), for $P_{h,d}$, $P_{h,d}^+$ and ${}^h B_e$
- [de Rham representations](../de-rham-representations.md), for $\theta$, $t$ and the filtration of $B_{\mathrm{dR}}$

## Proof depends on

- [The Lubin–Tate formal group over Z_{p^h} and the eigenspaces P^+_{h,1}](lubin-tate-formal-groups.md), for Proposition 7.35: the surjectivity of $\theta$ on $P_{h,1}^+$, $V_h \ne 0$, and Lemma 7.33 (the one-dimensionality of $V_h$, the surjectivity of the norm map onto $V_1 = \mathbb{Q}_p t$, the invertibility of nonzero elements of $V_h$ in $B_{\mathrm{cris}}$, and the filtration positions of $x$ and $\varphi^i(x)$)
- [Frobenius eigenspaces of B_cris^+ and the ring B_e](frobenius-eigenspaces-of-b-cris-plus.md), for $V_1 = \mathbb{Q}_p t$ (Theorem 7.28 (2)); and $\theta(P_{h,d}^+) = C$ follows as $\theta(xy^{d-1}) = c$ for $x, y \in P_{h,1}^+$ with $\theta(x) = c$, $\theta(y) = 1$
- the surjectivity of $V_{hr} \to V_h$ for all $h, r$, from which Fontaine–Ouyang deduce the existence of a compatible system; the simultaneous choice over all $h$ is left implicit in the source

## Expansion

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by L. Fargues and J.-M. Fontaine, "Courbes et fibrés vectoriels en théorie de Hodge p-adique" (locator to be checked), of which no readable copy is written on main.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.3.2, Definition 7.32 and Lemma 7.33 with its proof, p. 172; Proposition 7.35 (2) and the end of its proof, pp. 173–175; the paragraph before Definition 7.36, Definition 7.36, Proposition 7.37, p. 175.
