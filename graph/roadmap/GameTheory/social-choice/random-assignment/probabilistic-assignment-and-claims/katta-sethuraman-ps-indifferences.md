# Katta-Sethuraman probabilistic serial with ties

The probabilistic serial rule extends to preferences with indifferences while keeping ordinal efficiency and envy-freeness, but for three agents and three objects no rule on this full domain adds even weak strategy-proofness.

**Setting.** Agents $N$ and objects $O$ with $|N|=|O|=n\ge 1$; each agent has a weak order $\succsim_i$ on $O$. A random assignment is a bistochastic matrix $P\in\mathbb{R}^{N\times O}_{+}$. For lotteries $P_i,Q_i$, $P_i\succsim_i^{sd}Q_i$ if $\sum_{b\in U}P_{ib}\ge\sum_{b\in U}Q_{ib}$ for every upper contour set $U$ of $\succsim_i$. $P$ is ordinally efficient if no random assignment $Q$ has $Q_i\succsim_i^{sd}P_i$ for all $i$ with $Q_i\ne P_i$ for some $i$ for which $P_i\not\succsim_i^{sd}Q_i$; envy-free if $P_i\succsim_i^{sd}P_j$ for all $i,j$. A rule is weakly strategy-proof if no agent can report a preference yielding a lottery that strictly sd-dominates, under his true preference, his truthful lottery.

**Theorem (Katta and Sethuraman 2006).**

1. There is a rule on the full domain of weak orders, coinciding with probabilistic serial on strict profiles, that is ordinally efficient and envy-free; it is computed by a sequence of parametric maximum-flow problems.
2. With three agents and three objects, no rule on the full domain is ordinally efficient, envy-free and weakly strategy-proof.

## Expansion

- Model eating with ties as a flow network from agents to their top indifference classes; parametric max-flow identifies at each phase a bottleneck set of agents and objects exhausted together.
- Ordinal efficiency follows from an acyclicity characterization of sd-efficiency extended to weak preferences.
- Envy-freeness follows because all agents consume at unit speed from their best available classes.
- The impossibility is witnessed by an explicit profile in which every ordinally efficient envy-free assignment rewards some misreport.

## Depends on

None.

## Proof depends on

None.

## Sources

- A.-K. Katta, J. Sethuraman, A solution to the random assignment problem on the full preference domain, Journal of Economic Theory 131 (2006), 231–250: [doi:10.1016/j.jet.2005.05.001](https://doi.org/10.1016/j.jet.2005.05.001).
