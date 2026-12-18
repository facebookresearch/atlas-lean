# Svensson's serial dictatorship characterization

In deterministic house allocation, a rule is strategy-proof, nonbossy and neutral if and only if it is a serial dictatorship with a fixed order of agents.

**Setting.** Agents $N$ and objects $H$ with $|N|=|H|=n\ge 1$; each agent has a strict preference on $H$. A rule $f$ maps each profile $\succ$ to a bijection $f(\succ):N\to H$. It is

- strategy-proof if $f_i(\succ)\succsim_if_i(\succ'_i,\succ_{-i})$ for all $i$, $\succ$, $\succ'_i$;
- nonbossy if $f_i(\succ'_i,\succ_{-i})=f_i(\succ)$ implies $f(\succ'_i,\succ_{-i})=f(\succ)$;
- neutral if relabeling objects by a permutation $\rho$ of $H$ relabels the outcome: $f(\rho\succ)=\rho\circ f(\succ)$.

A serial dictatorship for an ordering $\pi$ of $N$ lets agents choose their favorite remaining object in the order $\pi$.

**Theorem (Svensson 1999).** A rule is strategy-proof, nonbossy and neutral if and only if it is a serial dictatorship for some fixed ordering of the agents.

## Expansion

- Serial dictatorships clearly satisfy the three axioms.
- Strategy-proofness and nonbossiness give group strategy-proofness and Maskin monotonicity of $f$.
- Neutrality at a profile where all agents share one ranking identifies the agent receiving the top object as a first dictator; monotonicity extends this to all profiles.
- Remove the first dictator and his object and induct on the remaining agents.

## Depends on

None.

## Proof depends on

None.

## Sources

- L.-G. Svensson, Strategy-proof allocation of indivisible goods, Social Choice and Welfare 16 (1999), 557–567: [doi:10.1007/s003550050160](https://doi.org/10.1007/s003550050160).
