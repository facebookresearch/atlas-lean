# Almost étale condition for a totally ramified Z_p-extension

Let $K$, $\bar K$, $v_K$ and $K_\infty$ be as on [Tate's trace theorem for a totally ramified Z_p-extension](tate-s-trace-theorem-for-a-totally-ramified-z-p-extension.md): $K$ a $p$-adic field in the sense of Fontaine–Ouyang, $v_K$ the valuation of $\bar K$ with $v_K(K^\times) = \mathbb{Z}$, and $K_\infty/K$ totally ramified Galois with group isomorphic to $\mathbb{Z}_p$. Let $L$ be a finite extension of $K_\infty$ in $\bar K$ and $M$ a field with $K_\infty \subseteq M \subseteq L$. Then for every $a > 0$ there is $x \in L$ with

$$v_K(x) > -a \quad \text{and} \quad \operatorname{Tr}_{L/M}(x) = 1. \qquad (1.69)$$

Fontaine–Ouyang call (1.69) the almost étale condition. The proof takes $\alpha \in \mathcal{O}_L$ with $v_K(\operatorname{Tr}_{L/M}(\alpha)) < a$ and $x = \alpha/\operatorname{Tr}_{L/M}(\alpha)$.

## Depends on

None among the pages.

## Proof depends on

- [Tate's trace theorem for a totally ramified Z_p-extension](tate-s-trace-theorem-for-a-totally-ramified-z-p-extension.md), for $\operatorname{Tr}_{L/M}(\mathcal{O}_L) \supseteq \mathfrak{m}_M$
- the existence of elements of $\mathfrak{m}_M$ of arbitrarily small positive valuation: $\mathfrak{m}_M \supseteq \mathfrak{m}_{K_\infty}$, and a uniformizer of $K_n$ has valuation $p^{-n}$ since $K_n/K$ is totally ramified of degree $p^n$
- in Brinon–Conrad's form (Theorem 13.1.2: $\operatorname{Tr}_{L/K_\infty}(\mathcal{O}_L) \supseteq \mathfrak{m}_{K_\infty}$), the intermediate case follows from $\operatorname{Tr}_{L/K_\infty} = \operatorname{Tr}_{M/K_\infty} \circ \operatorname{Tr}_{L/M}$ and $v_K(\operatorname{Tr}_{M/K_\infty}(y)) \ge v_K(y)$ for $y \in \mathcal{O}_M$: if every element of $\operatorname{Tr}_{L/M}(\mathcal{O}_L)$ had valuation $\ge a$, so would every element of $\operatorname{Tr}_{L/K_\infty}(\mathcal{O}_L)$

## Remarks

- See also on main: [An element of trace one with bounded denominator](../../../exists-trace-eq-one-mem-zpow-of-le-map-t.md).

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: §13.1, Theorem 13.1.2 (Tate; for a finite extension $M$ of $K_\infty$, the trace $\mathcal{O}_M \to \mathcal{O}_{K_\infty}$ has image containing $\mathfrak{m}_{K_\infty}$) and the remark after it calling $\mathcal{O}_{K_\infty} \to \mathcal{O}_M$ almost étale (p. 199). The page states an equivalent form, with an intermediate field $M$.
- For comparison, J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.2, Corollary 1.96 ((1.69)) with its proof, and Remark 1.97 ("(1.69) is called the almost étale condition."), p. 38.
