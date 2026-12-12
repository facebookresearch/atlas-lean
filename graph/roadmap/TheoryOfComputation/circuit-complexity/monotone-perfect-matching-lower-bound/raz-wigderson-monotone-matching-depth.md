# Raz–Wigderson theorem: Ω(n) monotone circuit depth lower bound for bipartite matching

Any monotone Boolean circuit deciding whether an $n \times n$ bipartite graph contains a perfect matching requires linear depth $\Omega(n)$, and hence any monotone formula requires exponential size $2^{\Omega(n)}$.

**Theorem (Raz and Wigderson, 1992).** Let $\mathrm{PM}_n : \{0, 1\}^{n^2} \to \{0, 1\}$ be the monotone Boolean function deciding whether an $n \times n$ bipartite graph has a perfect matching. Every monotone fan-in-2 Boolean circuit computing $\mathrm{PM}_n$ has depth $\Omega(n)$, and consequently every monotone Boolean formula computing $\mathrm{PM}_n$ has size $2^{\Omega(n)}$.

In contrast to non-monotone circuits, where bipartite perfect matching lies in $\mathsf{RNC}^2$ and $\mathsf{P}$, this establishes an exponential gap between monotone and non-monotone circuit depth (and formula size) for a problem in $\mathsf{P}$.

## Depends on

- [Monotone circuits for bipartite perfect matching need superpolynomial size](monotone-circuit-lower-bound-for-perfect-matching.md)
- [Depth](../boolean-circuits/boolean-formulas-substitution-depth-and-size/depth.md)

## Proof depends on

- [Depth](../boolean-circuits/boolean-formulas-substitution-depth-and-size/depth.md)

## Expansion

Formalize the monotone Karchmer–Wigderson communication game $\mathrm{KW}^+(f)$ and prove that its deterministic communication complexity equals the minimum monotone circuit depth of $f$. Following Raz and Wigderson (1992), prove the $\Omega(n)$ lower bound for the monotone Karchmer–Wigderson game of bipartite perfect matching via their probabilistic reduction from two-party set disjointness (and the intermediate fork/parity-mismatch search game on matchings of a complete bipartite graph), deducing the $\Omega(n)$ monotone depth bound and $2^{\Omega(n)}$ monotone formula size corollary.

## Sources

- R. Raz and A. Wigderson, "Monotone circuits for matching require linear depth", *Journal of the ACM* 39(3) (1992), 736–744 (conference version: *STOC 1990*, 287–292).
