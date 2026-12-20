# Landau–Russell operator-Chernoff tail bound for random Cayley graphs

For any finite group $G$ ($|G| \ge 2$), $\varepsilon \in (0, 1/2]$, and $b > 0$, choosing $k = \lceil (2\ln 2 / \varepsilon)^2 (\log_2 \Sigma(G) + b + 1) \rceil$ uniform random generators gives $\mathbb{P}[\lambda(X(G, S)) > \varepsilon] \le 2^{-b}$, where $\Sigma(G) = \sum_{\rho \in \widehat{G}} \dim \rho$.

Let $G$ be a finite group of order $|G| \ge 2$, and let

$$\Sigma(G) := \sum_{\rho \in \widehat{G}} \dim_{\mathbb{C}} \rho \le |G|$$

be the sum of the degrees of all pairwise non-isomorphic complex irreducible representations of $G$. Let $\varepsilon \in (0, 1/2]$, let $b > 0$, and let $k = \bigl\lceil (2 \ln 2 / \varepsilon)^2 (\log_2 \Sigma(G) + b + 1) \bigr\rceil$. If $s_1, \dots, s_k \in G$ are chosen independently and uniformly at random and $S = \{s_1, s_1^{-1}, \dots, s_k, s_k^{-1}\}$, then the largest nontrivial normalized eigenvalue modulus $\lambda(X(G, S))$ of the Cayley multigraph $X(G, S)$ satisfies

$$\mathbb{P}\bigl[\lambda(X(G, S)) > \varepsilon\bigr] \le 2^{-b}.$$

## Depends on

- [Spectral expander](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graphs/is-spectral-expander.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)

## Proof depends on

- [Spectral expander](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graphs/is-spectral-expander.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)
- [Sum of squares of the Wedderburn block sizes](../../../RepresentationTheory/finite-group-representations/characters-of-representations/wedderburn-sum-sq-eq-card.md)

## Expansion

Decompose into: (1) the Ahlswede–Winter operator Chernoff inequality (Landau–Russell Proposition 1) for sums of independent operator-valued random variables $p_i(\rho) = \frac{1}{2}(I + \frac{1}{2}(\rho(s_i) + \rho(s_i^{-1})))$ satisfying $0 \le p_i(\rho) \le I$ and $\mathbb{E}[p_i(\rho)] = \frac{1}{2} I$ with $\varepsilon \in (0, 1/2]$, (2) block decomposition of the normalized adjacency matrix on $\mathbf{1}^\perp$ over nontrivial irreps $\rho \in \widehat{G} \setminus \{1\}$, and (3) union bound over all nontrivial irreps weighted by $\dim \rho$ yielding total failure probability $\le \sum_{\rho \ne 1} (d_\rho / \Sigma(G)) 2^{-b} \le 2^{-b}$.

## Remarks

Landau and Russell (2004, Corollary 3) deduce that for every $\varepsilon \in (0, 1/2]$, choosing $k = \bigl((2 \ln 2)/\varepsilon + o(1)\bigr)^2 \log_2 \Sigma(G)$ independent uniform generators yields $\mathbb{E}[\lambda(X(G, S))] \le \varepsilon$.

## Sources

- Z. Landau and A. Russell, *Random Cayley graphs are expanders: a simple proof of the Alon–Roichman theorem*, Electron. J. Combin. 11(1) (2004), #R62, Theorem 2 and Corollary 3, [DOI: 10.37236/1815](https://doi.org/10.37236/1815).
