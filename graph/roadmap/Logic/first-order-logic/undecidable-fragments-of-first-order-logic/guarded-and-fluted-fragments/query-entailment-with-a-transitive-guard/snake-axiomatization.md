# The snake axiomatization and grid-closing query

The snake axiomatization $\varphi_{\mathbb S}$ conjoins a fluted two-variable guarded sentence $\varphi^{\mathrm{fg}}_{\mathbb S}$ (with $P$ as its sole transitive guard) and the negation of a four-variable Boolean conjunctive query $q_{\mathrm{clo}}$ that detects missing horizontal edges between adjacent grid cells.

Extend the snake signature $\sigma = \{B, T_0, T_1, T_2, E, H, V, P\}$ of [snake structures](snake-structures.md) to $\sigma^+ := \sigma \cup \{L, \bar H\}$, where $L \in \Sigma_{\mathrm{FO}}$ is a fresh unary predicate (marking the last column of a finite snake) and $\bar H \in \Sigma_{\mathrm{FO}}$ is a fresh binary predicate (marking the complement of $H$ relative to $P$). Write $\alpha(x) := \neg T_0(x) \land \neg T_1(x) \land \neg T_2(x)$ and $\beta(x) := \neg T_0(x) \land \neg T_1(x)$.

Define the following sentences over $\sigma^+$ in the fluted two-variable guarded fragment with single transitive guard $P$ ([guarded fragment with regular guards](guarded-fragment-with-regular-guards.md)):

1. **Propagation on even columns** (part I of $\varphi_{\mathrm{pro}}$):
   - $(\mathrm{PE1})\ \forall x_1\,\big(E(x_1) \to \forall x_2\,(H(x_1, x_2) \to \neg E(x_2))\big)$,
   - $(\mathrm{PE2})\ \forall x_1\,\big(E(x_1) \to (T_0(x_1) \to \forall x_2\,(H(x_1, x_2) \to T_2(x_2)))\big)$,
   - $(\mathrm{PE3})\ \forall x_1\,\big(E(x_1) \to (\neg T_0(x_1) \to \forall x_2\,(H(x_1, x_2) \to \alpha(x_2)))\big)$,
   - $(\mathrm{PE4})\ \forall x_1\,\big(E(x_1) \to \forall x_2\,(V(x_1, x_2) \to E(x_2))\big)$,
   - $(\mathrm{PE5})\ \forall x_1\,\big(E(x_1) \to (T_0(x_1) \to \forall x_2\,(V(x_1, x_2) \to T_1(x_2)))\big)$,
   - $(\mathrm{PE6})\ \forall x_1\,\big(E(x_1) \to (T_1(x_1) \to \forall x_2\,(V(x_1, x_2) \to T_2(x_2)))\big)$,
   - $(\mathrm{PE7})\ \forall x_1\,\big(E(x_1) \to (T_2(x_1) \to \forall x_2\,(V(x_1, x_2) \to \alpha(x_2)))\big)$,
   - $(\mathrm{PE8})\ \forall x_1\,\big(E(x_1) \to (\alpha(x_1) \to \forall x_2\,(V(x_1, x_2) \to \alpha(x_2)))\big)$,
   - $(\mathrm{PE9})\ \forall x_1\,\big(E(x_1) \to \neg \exists x_2\,(V(x_1, x_2) \land T_1(x_2) \land B(x_2))\big)$.

2. **Propagation on odd columns** (part II of $\varphi_{\mathrm{pro}}$):
   - $(\mathrm{PO1})\ \forall x_1\,\big(\neg E(x_1) \to \forall x_2\,(H(x_1, x_2) \to E(x_2))\big)$,
   - $(\mathrm{PO2}.i)$ for each $i \in \{0, 1, 2\}$: $\forall x_1\,\big(\neg E(x_1) \to (T_i(x_1) \to \forall x_2\,(H(x_1, x_2) \to T_i(x_2)))\big)$,
   - $(\mathrm{PO3})\ \forall x_1\,\big(\neg E(x_1) \to \forall x_2\,(V(x_1, x_2) \to \neg E(x_2))\big)$,
   - $(\mathrm{PO4})\ \forall x_1\,\big(\neg E(x_1) \to (T_2(x_1) \to \forall x_2\,(V(x_1, x_2) \to T_1(x_2)))\big)$,
   - $(\mathrm{PO5})\ \forall x_1\,\big(\neg E(x_1) \to (T_1(x_1) \to \forall x_2\,(V(x_1, x_2) \to T_0(x_2)))\big)$,
   - $(\mathrm{PO6})\ \forall x_1\,\big(\neg E(x_1) \to (\alpha(x_1) \to \forall x_2\,(V(x_1, x_2) \to \beta(x_2)))\big)$,
   - $(\mathrm{PO7})\ \forall x_1\,\big(\neg E(x_1) \to \forall x_2\,(V(x_1, x_2) \to \neg B(x_2))\big)$,
   - $(\mathrm{PO8})\ \forall x_1\,\big(\neg E(x_1) \to (\alpha(x_1) \to \forall x_2\,(H(x_1, x_2) \to \alpha(x_2)))\big)$.

3. **Propagation of bottom and last** (part III of $\varphi_{\mathrm{pro}}$):
   - $(\mathrm{PB1})\ \forall x_1\,\big(B(x_1) \to \forall x_2\,(H(x_1, x_2) \to B(x_2))\big)$,
   - $(\mathrm{PB2})\ \forall x_1\,\big(\neg B(x_1) \to \forall x_2\,(H(x_1, x_2) \to \neg B(x_2))\big)$,
   - $(\mathrm{PL})\ \forall x_1\,\big(L(x_1) \to \forall x_2\,(V(x_1, x_2) \to L(x_2))\big)$.

4. **Basic consistency** ($\varphi_{\mathrm{con}}$):
   - $(\mathrm{C1})\ \bigwedge_{i=0}^2 \forall x_1\,\big(T_i(x_1) \to \bigwedge_{j \in \{0, 1, 2\} \setminus \{i\}} \neg T_j(x_1)\big)$,
   - $(\mathrm{C2})\ \forall x_1\,\forall x_2\,\big(P(x_1, x_2) \to (H(x_1, x_2) \leftrightarrow \neg \bar H(x_1, x_2))\big)$.

5. **Grid-building sentences** ($\varphi_{\mathrm{grd}}$):
   - $(\mathrm{GVO1})\ \forall x_1\,\big(\neg E(x_1) \to (\neg T_0(x_1) \to \exists x_2\,(P(x_1, x_2) \land V(x_1, x_2)))\big)$,
   - $(\mathrm{GVO2})\ \forall x_1\,\big(\neg E(x_1) \to (T_0(x_1) \to \neg \exists x_2\,(V(x_1, x_2) \land \top))\big)$,
   - $(\mathrm{GVE1})\ \forall x_1\,\big(E(x_1) \to (\neg B(x_1) \to \exists x_2\,(P(x_1, x_2) \land V(x_1, x_2)))\big)$,
   - $(\mathrm{GVE2})\ \forall x_1\,\big(E(x_1) \to (B(x_1) \to \neg \exists x_2\,(V(x_1, x_2) \land \top))\big)$,
   - $(\mathrm{GH1})\ \forall x_1\,\big(\neg L(x_1) \to \exists x_2\,(P(x_1, x_2) \land H(x_1, x_2))\big)$,
   - $(\mathrm{GH2})\ \forall x_1\,\big(L(x_1) \to \neg \exists x_2\,(H(x_1, x_2) \land \top)\big)$.

6. **Initial element** ($\varphi_{\mathrm{ini}}$):
   - $(\mathrm{I})\ \exists x_1\,\big(B(x_1) \land T_0(x_1) \land E(x_1) \land \neg L(x_1)\big)$.

Let $\varphi_{\mathrm{pro}}$ be the conjunction of items 1–3, $\varphi_{\mathrm{con}}$ of item 4, $\varphi_{\mathrm{grd}}$ of item 5, and $\varphi_{\mathrm{ini}}$ of item 6, and set

$$
\varphi^{\mathrm{fg}}_{\mathbb S} := \varphi_{\mathrm{pro}} \land \varphi_{\mathrm{con}} \land \varphi_{\mathrm{ini}} \land \varphi_{\mathrm{grd}}.
$$

The *grid-closing conjunctive query* is the four-variable Boolean [conjunctive query](conjunctive-query-entailment.md)

$$
q_{\mathrm{clo}} := \exists x\,\exists y\,\exists z\,\exists t\,\big(V(x, y) \land H(y, z) \land V(z, t) \land \bar H(x, t)\big).
$$

The *snake axiomatization* is $\varphi_{\mathbb S} := \varphi^{\mathrm{fg}}_{\mathbb S} \land \neg q_{\mathrm{clo}}$, evaluated over $\sigma^+$-structures (or expansions thereof) in which $P$ is interpreted as a transitive relation.

## Remarks

Bednarczyk and Kieroński, KR 2025 (Section 5, pp. 96–97) define $\varphi_{\mathbb S} := \varphi_{\mathrm{pro}} \land \varphi_{\mathrm{con}} \land \varphi_{\mathrm{ini}} \land \varphi_{\mathrm{grd}} \land \neg q_{\mathrm{clo}}$, print $q_{\mathrm{clo}}$, $(\mathrm{GH1})$ and $(\mathrm{C2})$ explicitly, and delegate the full list of conjuncts to the extended version arXiv:2509.09218v1, an unrefereed preprint (Appendix C.1, Definition C.1, p. 15). In Definition C.1, both item 5 and item 6 carry the parenthetical label $\varphi_{\mathrm{ini}}$; item 5 is $\varphi_{\mathrm{grd}}$ as described in KR 2025 (p. 96). The page writes explicit parentheses for the quantifier scopes of all conjuncts and writes $\exists x_2\,(V(x_1, x_2) \land \top)$ and $\exists x_2\,(H(x_1, x_2) \land \top)$ to display the atomic guards in $(\mathrm{GVO2})$, $(\mathrm{GVE2})$ and $(\mathrm{GH2})$.

## Depends on

- [Guarded fragment with regular guards](guarded-fragment-with-regular-guards.md)
- [Conjunctive query entailment](conjunctive-query-entailment.md)
- [Snake structures](snake-structures.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards", in *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, 2025, pp. 89–99, [doi:10.24963/kr.2025/9](https://doi.org/10.24963/kr.2025/9); open-access proceedings PDF at <https://proceedings.kr.org/2025/9/kr2025-0009-bednarczyk-et-al.pdf>: Section 5, pp. 96–97.
- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards (Extended Version)", arXiv:2509.09218v1 (11 September 2025), <https://arxiv.org/abs/2509.09218v1>, an unrefereed preprint: Appendix C.1, Definition C.1, p. 15.
