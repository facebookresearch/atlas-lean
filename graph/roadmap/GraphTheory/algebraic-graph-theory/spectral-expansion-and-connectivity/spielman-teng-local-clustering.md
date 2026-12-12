# Spielman–Teng local graph clustering theorem (Nibble algorithm)

A low-conductance cluster near a given seed vertex can be discovered in time proportional only to the volume of the cluster, independent of the total size of the ambient graph, via truncated random walks.

**Theorem (Spielman and Teng, 2004/2013).** Let $G = (V, E)$ be an undirected graph and let $C \subseteq V$ be a vertex subset with volume $\mathrm{vol}(C) \le \frac{1}{2}\mathrm{vol}(V)$ and conductance $\Phi(C) \le \phi$. There exists a local algorithm (`Nibble`) such that for at least half the volume of starting vertices $v \in C$, when invoked from $v$ with target volume $v_0 \ge \mathrm{vol}(C)$ and conductance parameter $\phi$, the algorithm outputs a cut $S \subseteq V$ satisfying:

1. $\Phi(S) = O\!\left(\sqrt{\phi \log^3 v_0}\right)$;
2. $\mathrm{vol}(S \cap C) \ge \frac{1}{2}\mathrm{vol}(C)$;
3. running time $O\!\left(v_0 \cdot \mathrm{poly}(\log v_0) / \phi^2\right)$, independent of $|V|$ and $|E|$.

Iterating `Nibble` yields nearly-linear-time balanced graph partitioning.

## Depends on

- [A connected regular multigraph with self-loops has an inverse-polynomial spectral gap](connected-regular-multigraphs-have-a-spectral-gap.md)

## Proof depends on

- [A connected regular multigraph with self-loops has an inverse-polynomial spectral gap](connected-regular-multigraphs-have-a-spectral-gap.md)

## Expansion

Define graph conductance $\Phi(S) = |E(S, \bar{S})| / \min(\mathrm{vol}(S), \mathrm{vol}(\bar{S}))$, lazy random walks $p_t = W^t \chi_v$, and the Lovász–Simonovits mixing curve $I(p, x)$ (maximum probability mass on sets of volume $x$). Prove: (1) the Lovász–Simonovits curve-evolution inequality showing that if every sweep cut of $p_t$ has conductance $\ge \psi$, then $I(p_t, x)$ decays exponentially at rate $(1 - \psi^2 / 8)^t$; (2) truncating small entries below threshold $\varepsilon$ perturbs $L_1$ mass by at most $t \varepsilon \cdot \mathrm{vol}$ while bounding support size by $1/\varepsilon$; and (3) since a walk started from a typical vertex of $C$ retains probability mass $\ge 1 - O(t \phi)$ inside $C$, some sweep cut within $t = O(\phi^{-1})$ steps must achieve conductance $O(\sqrt{\phi \log v_0})$.

## Sources

- D. A. Spielman and S.-H. Teng, "A local clustering algorithm for massive graphs and its application to nearly linear time graph partitioning", *SIAM Journal on Computing* 42(1) (2013), 1–26 (conference version: *STOC 2004*, 81–90).
