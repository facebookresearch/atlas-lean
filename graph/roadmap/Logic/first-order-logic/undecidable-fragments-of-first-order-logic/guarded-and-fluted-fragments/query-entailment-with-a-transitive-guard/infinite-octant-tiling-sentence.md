# The infinite octant tiling sentence

For a finite tiling system $\mathcal D = (\mathcal T, \mathcal V, \mathcal H)$, the infinite octant tiling sentence $\varphi_{\mathcal D}$ assigns a unique tile predicate to every snake element outside the irrelevant top odd positions, enforces horizontal and vertical tile compatibility along $H$ and $V$, and forbids the last-column predicate $L$.

Let $\mathcal D = (\mathcal T, \mathcal V, \mathcal H)$ be a tiling system as in [the octant tiling problem](octant-tiling-problem.md), and let $\sigma^+ = \{B, T_0, T_1, T_2, E, H, V, P, L, \bar H\}$ and $\varphi^{\mathrm{fg}}_{\mathbb S}$ be those of [the snake axiomatization and grid-closing query](snake-axiomatization.md). Take pairwise distinct fresh unary predicate symbols $T_t \in \Sigma_{\mathrm{FO}}$ (disjoint from $\sigma^+$) for each $t \in \mathcal T$, and set $\sigma_{\mathcal D} := \sigma^+ \cup \{T_t : t \in \mathcal T\}$.

Write $\mathrm{irrel}(x_1) := T_0(x_1) \land \neg E(x_1)$. With the convention that an empty disjunction is $\bot$ and an empty conjunction is $\top$, define the sentence $\varphi_{\mathcal D}$ over $\sigma_{\mathcal D}$ as the conjunction of the following five clauses:

1. **Tile assignment (partition of non-irrelevant elements):**

    $$
    \forall x_1\,\Big(\Big(\mathrm{irrel}(x_1) \lor \bigvee_{t \in \mathcal T} T_t(x_1)\Big) \land \bigwedge_{t \in \mathcal T} \big(\mathrm{irrel}(x_1) \to \neg T_t(x_1)\big) \land \bigwedge_{\substack{t, t' \in \mathcal T \\ t \neq t'}} \neg\big(T_t(x_1) \land T_{t'}(x_1)\big)\Big).
    $$

2. **Horizontal compatibility along $H$:**

    $$
    \bigwedge_{t \in \mathcal T} \forall x_1\,\Big(T_t(x_1) \to \forall x_2\,\Big(H(x_1, x_2) \to \bigvee_{(t, t') \in \mathcal H} T_{t'}(x_2)\Big)\Big).
    $$

3. **Vertical compatibility along $V$ in odd columns (ignoring the edge from $T_1$ into the irrelevant top element $T_0$):**

    $$
    \bigwedge_{t \in \mathcal T} \forall x_1\,\Big(T_t(x_1) \to \neg E(x_1) \to \neg T_1(x_1) \to \forall x_2\,\Big(V(x_1, x_2) \to \bigvee_{(t, t') \in \mathcal V} T_{t'}(x_2)\Big)\Big).
    $$

4. **Vertical compatibility along $V$ in even columns (where $V$ points downward):**

    $$
    \bigwedge_{t \in \mathcal T} \forall x_1\,\Big(T_t(x_1) \to E(x_1) \to \forall x_2\,\Big(V(x_1, x_2) \to \bigvee_{(t', t) \in \mathcal V} T_{t'}(x_2)\Big)\Big).
    $$

5. **Enforcement of an infinite grid:**

    $$
    \forall x_1\,\neg L(x_1).
    $$

Define the combined reduction sentence $\psi_{\mathcal D} := \varphi^{\mathrm{fg}}_{\mathbb S} \land \varphi_{\mathcal D}$.

## Remarks

Bednarczyk and Kieroński, KR 2025 (Section 5, p. 97) specify $\varphi_{\mathcal D}$ as asserting that all elements of snakes except the top odd ones (which are irrelevant to the reduction) are labelled by exactly one $T_t$ and that $H$- and $V$-connected elements respect $\mathcal H$ and $\mathcal V$; Appendix C.4 (p. 20) of the extended version arXiv:2509.09218v1, an unrefereed preprint, writes out the conjuncts of $\varphi_{\mathcal D}$. Both $\varphi_{\mathcal D}$ and $\psi_{\mathcal D}$ belong to the fluted two-variable guarded fragment with single transitive guard $P$ ([guarded fragment with regular guards](guarded-fragment-with-regular-guards.md)), and $\psi_{\mathcal D} \land \neg q_{\mathrm{clo}} = \varphi_{\mathbb S} \land \varphi_{\mathcal D}$. In Appendix C.4 (p. 20), the third conjunct (consistency with $\mathcal V$ for odd columns) omits $\neg T_1(x_1)$ (and does not disjoin $\mathrm{irrel}(x_2)$); the page includes $\neg T_1(x_1)$ so that the irrelevant top odd elements are excluded as stated in KR 2025 (p. 97). The page also expands the exclusive disjunction in clause 1 explicitly and records the empty-disjunction and empty-conjunction conventions (covering $\mathcal T = \emptyset$).

## Depends on

- [Guarded fragment with regular guards](guarded-fragment-with-regular-guards.md)
- [The octant tiling problem](octant-tiling-problem.md)
- [The snake axiomatization and grid-closing query](snake-axiomatization.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards", in *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, 2025, pp. 89–99, [doi:10.24963/kr.2025/9](https://doi.org/10.24963/kr.2025/9); open-access proceedings PDF at <https://proceedings.kr.org/2025/9/kr2025-0009-bednarczyk-et-al.pdf>: Section 5, p. 97.
- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards (Extended Version)", arXiv:2509.09218v1 (11 September 2025), <https://arxiv.org/abs/2509.09218v1>, an unrefereed preprint: Appendix C.4, p. 20.
