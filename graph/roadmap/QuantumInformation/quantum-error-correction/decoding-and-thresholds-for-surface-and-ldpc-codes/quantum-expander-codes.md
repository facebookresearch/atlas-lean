# Quantum expander codes from hypergraph products of expander graphs

Taking the hypergraph product of a classical Sipser–Spielman expander code whose $(d_V, d_C)$-biregular Tanner graph $G = (V \cup C, E)$ has two-sided $(\gamma, \delta)$-vertex expansion ($\delta < 1/2$) produces a constant-rate quantum LDPC code family $[[n, k, d]]$ with $k = \Theta(n)$, constant stabilizer check weight $d_V + d_C$, and distance $d \ge \gamma \min(|V|, |C|) = \Theta(\sqrt{n})$.

Let $G = (V \cup C, E)$ be a $(d_V, d_C)$-biregular bipartite graph ($|V| = n_0 > m_0 = |C|$, $d_V < d_C$) with biadjacency parity-check matrix $H \in \mathbb{F}_2^{m_0 \times n_0}$. Call $G$ a *two-sided $(\gamma, \delta)$-expander* ($\gamma > 0$, $\delta \in (0, 1/2)$) if every subset $S \subseteq V$ with $|S| \le \gamma n_0$ satisfies $|N(S)| \ge (1 - \delta) d_V |S|$, and every subset $T \subseteq C$ with $|T| \le \gamma m_0$ satisfies $|N(T)| \ge (1 - \delta) d_C |T|$.

(Leverrier–Tillich–Zémor 2015, Section III) The *quantum expander code* $\mathcal{Q} = \mathrm{{HGP}}(H, H)$ formed by the hypergraph product of $H$ with itself is a CSS quantum LDPC code with:

**(1) Constant rate and bounded check weight.** Physical qubit count $n = n_0^2 + m_0^2$, stabilizer check weight at most $d_V + d_C = O(1)$, and logical qubit count $k \ge (n_0 - m_0)^2 = \Theta(n)$ (constant asymptotic encoding rate $k / n \ge (1 - d_V/d_C)^2 / (1 + (d_V/d_C)^2) > 0$).

**(2) Square-root minimum distance.** Because two-sided $(\gamma, \delta)$-expansion with $\delta < 1/2$ guarantees that every nonzero codeword of $\ker H$ has weight $> \gamma n_0$ and every nonzero codeword of $\ker H^T$ has weight $> \gamma m_0$, the hypergraph-product distance formula $d(\mathrm{{HGP}}(H, H)) = \min(d(\ker H), d(\ker H^T))$ yields

$$
d > \gamma \min(n_0, m_0) = \gamma m_0 = \Theta(\sqrt{n})
$$

(and $d > \gamma n_0$ whenever $H$ has full row rank so $\ker H^T = \{0\}$).

## Proof sketch

By the classical Sipser–Spielman expander-code distance bound applied to both sides of the two-sided $(\gamma, \delta)$-expander with $\delta < 1/2$, any nonempty $S \subseteq V$ of size $\le \gamma n_0$ has at least $(1 - 2\delta) d_V |S| > 0$ unique neighbors in $C$, so no nonzero vector of weight $\le \gamma n_0$ lies in $\ker H$; symmetrically, no nonzero vector of weight $\le \gamma m_0$ lies in $\ker H^T$. Substituting $d(\ker H) > \gamma n_0$ and $d(\ker H^T) > \gamma m_0$ into the hypergraph-product parameter theorem yields $n = n_0^2 + m_0^2$, $k = \dim(\ker H)^2 + \dim(\ker H^T)^2 \ge (n_0 - m_0)^2$, check weight $\le d_V + d_C$, and $d > \gamma \min(n_0, m_0)$.

## Depends on

- [Parameters of hypergraph product codes](../homological-quantum-ldpc-codes/parameters-of-hypergraph-product-codes.md)
- [Expander code distance](../../../InformationTheory/error-correcting-codes/graph-based-and-expander-codes/expander-code-distance.md)

## Proof depends on

- [Parameters of hypergraph product codes](../homological-quantum-ldpc-codes/parameters-of-hypergraph-product-codes.md)
- [Expander code distance](../../../InformationTheory/error-correcting-codes/graph-based-and-expander-codes/expander-code-distance.md)

## Sources

- A. Leverrier, J.-P. Tillich and G. Zémor, *Quantum expander codes*, Proc. 56th Annual IEEE FOCS (2015), 810–824, Section III. <https://doi.org/10.1109/FOCS.2015.55>
