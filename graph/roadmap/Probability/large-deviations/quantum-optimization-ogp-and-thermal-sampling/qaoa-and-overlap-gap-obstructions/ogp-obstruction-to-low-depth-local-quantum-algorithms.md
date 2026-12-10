# OGP obstruction to low-depth local quantum algorithms and QAOA

Whenever a random spin-glass or sparse Max-$k$-XOR model exhibits the symmetric $m$-OGP at threshold $\mu$, no low-depth local quantum algorithm (including QAOA of constant depth on $p$-spin models or depth $o(\log N)$ on sparse hypergraphs) can surpass energy $\mu$.

Let $(H_N)_{N \ge 1}$ be a random even $q$-spin glass ($q \ge 4$) or a large-degree sparse random Max-$q$-XOR / hypergraph MaxCut model satisfying the symmetric ensemble $m$-OGP at threshold $\mu < E_*$ with overlap gap $(\nu_1, \nu_2)$.

1. (Sparse hypergraph / Max-$q$-XOR barrier up to logarithmic depth) For any local quantum algorithm (in particular depth-$p$ QAOA) on a sparse random $D$-regular $q$-uniform hypergraph with depth $p \le c \log N$ (for a sufficiently small constant $c = c(D, q) > 0$), the expected achieved energy per vertex satisfies

$$
\limsup_{N \to \infty} \mathbb{E}_{G, \mathrm{alg}}\!\left[\frac{H_N(Z)}{N}\right] \le \mu < E_*,
$$

and the probability of outputting a configuration with energy above $\mu + \varepsilon$ vanishes as $N \to \infty$.
2. (Dense $q$-spin barrier for constant-depth QAOA) For the pure even $q$-spin glass ($q \ge 4$) and any constant depth $p = O(1)$, the limiting QAOA energy satisfies $\sup_{\boldsymbol{\gamma}, \boldsymbol{\beta}} V_{p, q}(\boldsymbol{\gamma}, \boldsymbol{\beta}) \le \mu < E_*(q)$.

## Depends on

- [Existence of the overlap-gap property in even p-spin models](multi-ogp-in-even-p-spin-models.md)
- [Concentration and resampling stability of bounded-depth local quantum circuits](concentration-and-stability-of-local-quantum-circuits.md)

## Proof depends on

- [Existence of the overlap-gap property in even p-spin models](multi-ogp-in-even-p-spin-models.md)
- [Concentration and resampling stability of bounded-depth local quantum circuits](concentration-and-stability-of-local-quantum-circuits.md)

## Expansion

Decompose into: (a) the interpolation-stability contradiction argument: assuming an algorithm exceeds $\mu$ with non-negligible probability, construct $m$ correlated disorder copies whose outputs have high energy; (b) Ramsey / pigeonhole extraction of an $m$-tuple whose pairwise overlaps all lie in the forbidden gap $(\nu_1, \nu_2)$ using discrete-step stability and concentration; (c) extension from constant depth $O(1)$ to $c \log N$ depth via Anshu–Metger quantum concentration; and (d) explicit $q$-spin OGP gap verification for QAOA.

## Sources

- C.-N. Chou, P. J. Love, J. S. Sandhu, and J. Shi, *Limitations of local quantum algorithms on random MAX-$k$-XOR and beyond*, in 49th International Colloquium on Automata, Languages, and Programming (ICALP 2022), LIPIcs 229 (2022), 41:1–41:20, Theorem 1, [DOI:10.4230/LIPIcs.ICALP.2022.41](https://doi.org/10.4230/LIPIcs.ICALP.2022.41).
- J. Basso, D. Gamarnik, S. Mei, and L. Zhou, *Performance and limitations of the QAOA at constant levels on large sparse hypergraphs and spin glass models*, FOCS 2022, 335–343, Theorem 4, [DOI:10.1109/FOCS54457.2022.00039](https://doi.org/10.1109/FOCS54457.2022.00039).
- A. Anshu and T. Metger, *Concentration bounds for quantum states and limitations on the QAOA from polynomial approximations*, Quantum 7 (2023), 999, Theorem 1, [DOI:10.22331/q-2023-05-11-999](https://doi.org/10.22331/q-2023-05-11-999).
