# Principal ideals coprime to the conductor of an order

Let $K$ be a number field with
ring of integers $\mathcal{O}_K$ (`integralClosure ℤ K`), let $O$ be an order in $K$
(`NumberField.IsOrder`) with inclusion $\iota : O \hookrightarrow \mathcal{O}_K$, and let
$\mathfrak{c} = \{x \in \mathcal{O}_K : x\mathcal{O}_K \subseteq O\}$ be its conductor. If
$\beta \in O$ and $\beta\mathcal{O}_K + \mathfrak{c} = \mathcal{O}_K$, then
$\beta\mathcal{O}_K \cap O = \beta O$, that is, $\iota^{-1}(\iota(\beta)\mathcal{O}_K) =
\beta O$.

This is K. Conrad, *The conductor ideal of an order*, Corollary 3.10 with its proof (p. 7): the
indices $[O : \beta\mathcal{O}_K \cap O]$ and $[\mathcal{O}_K : \beta\mathcal{O}_K]$ agree by
Theorem 3.8, and both $[\mathcal{O}_K : \beta\mathcal{O}_K]$ and $[O : \beta O]$ equal
$|N_{K/\mathbb{Q}}(\beta)|$ (`NumberField.IsOrder.natCard_quotient_span_singleton_eq_abs_norm`;
Conrad, footnote 4, p. 14). For $\beta = 0$ both sides are $0$.
