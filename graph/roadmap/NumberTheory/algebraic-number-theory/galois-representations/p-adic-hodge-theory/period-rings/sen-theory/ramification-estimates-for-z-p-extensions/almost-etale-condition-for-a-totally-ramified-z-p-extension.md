# Almost étale condition for a totally ramified Z_p-extension

Let $K$, $\bar K$, $v_K$ and $K_\infty$ be as on [Tate's trace theorem for a totally ramified Z_p-extension](tate-s-trace-theorem-for-a-totally-ramified-z-p-extension.md): $K$ a $p$-adic field in the sense of Fontaine–Ouyang, $v_K$ the valuation of $\bar K$ with $v_K(K^\times) = \mathbb{Z}$, and $K_\infty/K$ totally ramified Galois with group isomorphic to $\mathbb{Z}_p$. Let $L$ be a finite extension of $K_\infty$ in $\bar K$ and $M$ a field with $K_\infty \subseteq M \subseteq L$. Then for every $a > 0$ there is $x \in L$ with

$$v_K(x) > -a \quad \text{and} \quad \operatorname{Tr}_{L/M}(x) = 1. \qquad (1.69)$$

Fontaine–Ouyang call (1.69) the almost étale condition. The proof takes $\alpha \in \mathcal{O}_L$ with $v_K(\operatorname{Tr}_{L/M}(\alpha)) < a$ and $x = \alpha/\operatorname{Tr}_{L/M}(\alpha)$.

See also: [An element of trace one with bounded denominator](../../../exists-trace-eq-one-mem-zpow-of-le-map-t.md).

## Depends on

None among the pages.

## Proof depends on

- [Tate's trace theorem for a totally ramified Z_p-extension](tate-s-trace-theorem-for-a-totally-ramified-z-p-extension.md), for $\operatorname{Tr}_{L/M}(\mathcal{O}_L) \supseteq \mathfrak{m}_M$
- the existence of elements of $\mathfrak{m}_M$ of arbitrarily small positive valuation: $\mathfrak{m}_M \supseteq \mathfrak{m}_{K_\infty}$, and a uniformizer of $K_n$ has valuation $p^{-n}$ since $K_n/K$ is totally ramified of degree $p^n$

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: §14.1, Lemma 14.1.3 with its proof (p. 237): for finite extensions $M_1 \supseteq M_2 \supseteq K_\infty$ and every $c_1 > 0$, an element of $M_1$ with trace $1$ to $M_2$ and valuation greater than $-c_1$, built from Theorem 13.1.2 (Tate, p. 199) and elements of $\mathfrak{m}_{M_2}$ of arbitrarily small valuation; after Theorem 13.1.2 they describe the extension $\mathcal{O}_{K_\infty} \to \mathcal{O}_M$ as almost étale (p. 199). Brinon–Conrad normalize $v(p) = 1$, which does not affect a statement for every $a > 0$.
- For comparison, J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.2, Corollary 1.96 ((1.69)) with its proof, and Remark 1.97 ("(1.69) is called the almost étale condition."), p. 38.
