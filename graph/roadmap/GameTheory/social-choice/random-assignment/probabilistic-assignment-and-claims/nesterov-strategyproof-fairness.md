# Nesterov's fairness-efficiency impossibility

With enough agents and objects and strict preferences, no strategy-proof random object allocation mechanism is both ordinally efficient and weakly envy-free; three agents and objects are not enough for this. With at least three, no strategy-proof mechanism is both ex post efficient and fully envy-free. Envy is measured by stochastic dominance.

**Setting.** Agents $N$ and objects $O$ with $|N|=|O|=n\ge 3$; each agent has a strict ranking of $O$. A mechanism maps profiles to bistochastic matrices $P$. Comparisons use first-order stochastic dominance $\succsim_i^{sd}$. The mechanism is

- strategy-proof if truthful reporting gives each agent a lottery that sd-dominates, under his true ranking, the lottery from any misreport;
- ordinally efficient if no bistochastic matrix gives every agent a lottery that sd-dominates his lottery in $P$, with a strict improvement for some agent;
- ex post efficient if each $P$ is a convex combination of Pareto efficient deterministic assignments;
- weakly envy-free if no agent's lottery is strictly sd-dominated, under his own ranking, by another agent's lottery.

**Theorem (Nesterov 2017).** In the strict-preference random assignment model there is an $n_0\ge4$ such that for every $n\ge n_0$ strategy-proofness is incompatible with simultaneously requiring ordinal efficiency and weak SD-envy-freeness. The separate impossibility using ex post efficiency holds for every $n\ge3$ and requires full SD-envy-freeness: each agent's lottery must SD-dominate every other agent's lottery under that agent's own ranking.

**The case of three agents.** For $n=3$ the first incompatibility fails: uniform random serial dictatorship is strategy-proof, and at each of the $216$ profiles of strict rankings it is ordinally efficient and weakly envy-free. The smallest possible $n_0$ still has to be read off the source or proved.

**Remarks.** Random serial dictatorship is strategy-proof and ex post efficient and treats equals equally, but it is not fully envy-free; probabilistic serial is envy-free and efficient but not strategy-proof.

## Expansion

- For the second statement, reduce to three agents and three objects by embedding, letting extra agents and objects form fixed top pairs. The first statement has no such reduction, since it fails for three; embed instead a size for which it has been proved.
- Use strategy-proofness to link assignments across profiles differing in one agent's report, tracking cumulative probabilities.
- At specific profiles, ordinal efficiency forbids trades of probability shares that improve every agent involved, and ex post efficiency forbids positive probability on assignments with Pareto-improving swaps.
- Combining these constraints along a chain of profiles contradicts the fairness condition: for the first statement some agent's lottery is strictly sd-dominated by another's, and for the second some agent's lottery fails to sd-dominate another's.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. S. Nesterov, Fairness and efficiency in strategy-proof object allocation mechanisms, Journal of Economic Theory 170 (2017), 145–168: [doi:10.1016/j.jet.2017.05.004](https://doi.org/10.1016/j.jet.2017.05.004).
