# Axiomatic characterizations of probabilistic serial

The probabilistic serial mechanism is the only random assignment rule that is ordinally fair and non-wasteful, and the only one that is sd-efficient, sd-envy-free and weakly invariant.

**Setting.** Agents $N$ with $|N|=n$; a finite set $O$ of objects with integer supplies $q_a\ge 1$ and a null object $\varnothing$ of supply $n$; each agent has a strict ranking of $O\cup\{\varnothing\}$ and unit demand. A random assignment is a matrix $P\ge0$ with unit row sums and column sums at most supplies. It is

- ordinally fair if for all $i,j$ and $a$ with $P_{ia}>0$: $\sum_{b\succsim_ia}P_{ib}\le\sum_{b\succsim_ja}P_{jb}$;
- non-wasteful if $P_{ib}>0$ and $a\succ_ib$ imply that $a$ is fully assigned, $\sum_kP_{ka}=q_a$;
- sd-efficient and sd-envy-free in the usual stochastic-dominance sense.

A mechanism is weakly invariant if, whenever agent $i$ changes his report only by reordering objects below some object $a$, his own probabilities for $a$ and every object he ranks above $a$ are unchanged.

**Theorem (Hashimoto, Hirata, Kesten, Kurino and Unver 2014).**

1. Probabilistic serial is the unique mechanism whose outcome is always ordinally fair and non-wasteful.
2. Probabilistic serial is the unique mechanism that is sd-efficient, sd-envy-free and weakly invariant.

## Expansion

- Show probabilistic serial satisfies all axioms via the eating-time interpretation of cumulative shares.
- For uniqueness in 1, induct on the eating phases: ordinal fairness equalizes cumulative top shares, and non-wastefulness forces exhaustion timing to match the eating process.
- For 2, use weak invariance to reduce any profile to one where sd-efficiency and sd-envy-freeness pin down the first phase, then iterate.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Hashimoto, D. Hirata, O. Kesten, M. Kurino, M. U. Unver, Characterizations of the Probabilistic Serial Mechanism, Theoretical Economics 9 (2014); working-paper version of the same paper: [doi:10.2139/ssrn.1601178](https://doi.org/10.2139/ssrn.1601178).
