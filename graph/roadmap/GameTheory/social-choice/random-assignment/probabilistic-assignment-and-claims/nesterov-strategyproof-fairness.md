# Nesterov's fairness-efficiency impossibility

With at least three agents and objects and strict preferences, no strategy-proof random object allocation mechanism is both ex post efficient and weakly envy-free.

**Setting.** Agents $N$ and objects $O$ with $|N|=|O|=n\ge 3$; each agent has a strict ranking of $O$. A mechanism maps profiles to bistochastic matrices $P$. Comparisons use first-order stochastic dominance $\succsim_i^{sd}$. The mechanism is

- strategy-proof if truthful reporting gives each agent a lottery that sd-dominates, under his true ranking, the lottery from any misreport;
- ex post efficient if each $P$ is a convex combination of Pareto efficient deterministic assignments;
- weakly envy-free if no agent's lottery is strictly sd-dominated, under his own ranking, by another agent's lottery.

**Theorem (Nesterov 2017).** In the strict-preference random assignment model, strategy-proofness is incompatible with simultaneously requiring ordinal efficiency and weak SD-envy-freeness. The separate impossibility using ex post efficiency requires full SD-envy-freeness: each agent's lottery must SD-dominate every other agent's lottery under that agent's own ranking.

**Remarks.** Random serial dictatorship is strategy-proof and ex post efficient but satisfies only equal treatment of equals; probabilistic serial is envy-free and efficient but not strategy-proof.

## Expansion

- Reduce to three agents and three objects by embedding, letting extra agents and objects form fixed top pairs.
- Use strategy-proofness to link assignments across profiles differing in one agent's report, tracking cumulative probabilities.
- Ex post efficiency forbids positive probability on assignments with Pareto-improving swaps at specific profiles.
- Combining these constraints along a chain of profiles produces an agent whose lottery is strictly sd-dominated by another's, contradicting weak envy-freeness.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. S. Nesterov, Fairness and efficiency in strategy-proof object allocation mechanisms, Journal of Economic Theory 170 (2017), 145–168: [doi:10.1016/j.jet.2017.05.004](https://doi.org/10.1016/j.jet.2017.05.004).
