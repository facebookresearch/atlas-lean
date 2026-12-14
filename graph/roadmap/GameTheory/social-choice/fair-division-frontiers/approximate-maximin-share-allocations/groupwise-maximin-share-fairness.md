# Groupwise maximin share fairness

Throughout, $N$ is a set of agents (finite in the source; the definition does not need it) and $M$ a finite set of indivisible goods; agent $i$ has an additive valuation $v_i(S) = \sum_{g \in S} v_i(g)$ with real values $v_i(g)$ (nonnegative in the source; the definition does not use it). An allocation $X$ gives each good $g$ to an agent, so it is complete, and agent $k$ receives $X_k = \{g \in M : X(g) = k\}$. For a finite set of agents $S \subseteq N$ and $i \in S$, the maximin share of $i$ restricted to $S$ is $\mu_i^S(X) = \max \min_{k \in S} v_i(P_k)$, the maximum over partitions $(P_k)_{k \in S}$ of $\bigcup_{k \in S} X_k$ into $\lvert S\rvert$ bundles indexed by $S$, some of which may be empty. For a real number $\alpha$ (in $(0, 1]$ in the source), $X$ is $\alpha$-GMMS if $v_i(X_i) \ge \alpha\, \mu_i^S(X)$ for every finite set $S$ of agents and every $i \in S$.

## Sources

- S. Barman, A. Biswas, S. K. Krishnamurthy, Y. Narahari, "Groupwise Maximin Fair Allocation of Indivisible Goods", AAAI 2018, arXiv:1711.07621.
- G. Amanatidis, E. Markakis, A. Ntokos, "Multiple Birds with One Stone: Beating 1/2 for EFX and GMMS via Envy Cycle Elimination", AAAI 2020; Theoretical Computer Science 841 (2020), arXiv:1909.07650.
