# Marked HyperLTL traces encode recurring triangular tilings

From an instance $(C,\mathcal T,\tau_0)$ of recurring tiling below the diagonal, one can effectively construct a HyperLTL sentence over distinct propositions $x,z$ and $p_\tau$ for $\tau\in\mathcal T$. Its models are exactly the sets $\{t_i:i\in\mathbb N\}$ obtained from tilings $f$ witnessing that the instance is positive. The trace $t_i$ has letter $\{p_{f(i,j)}\}$ at each time $j<i$, letter $\{x,p_{f(i,i)}\}$ at time $i$, and letter $\{z\}$ at every time $j>i$. Thus matching applies only to pairs of cells inside the triangle, and the row condition says that at the marker time of each trace, some trace carries $p_{\tau_0}$. In particular, the instance is positive exactly when the sentence has a model of ultimately periodic traces.

## Depends on

- [HyperLTL](../hyperltl.md)
- [Ultimately periodic sequences](../../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic.md)
- [Recurring tiling below the diagonal](recurring-tiling-below-diagonal.md)

## Proof depends on

None.

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", Logical Methods in Computer Science 21(1), 2025, article 3, doi:10.46298/lmcs-21(1:3)2025, arXiv:2303.16699v5, proof of Lemma 3.3, pp. 3:7–3:8, and proof of Theorem 3.4, p. 3:9.
