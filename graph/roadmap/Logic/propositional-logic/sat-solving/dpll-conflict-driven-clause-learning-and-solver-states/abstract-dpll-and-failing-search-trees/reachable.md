# Finite reachability in Abstract DPLL

Fix a [rule set](../../../dpll-algorithm/abstract-dpll-states-and-decision-levels/rule-set.md) $R$ and a finite set $F$ of input clauses. A [state](../../../dpll-algorithm/abstract-dpll-states-and-decision-levels/state.md) $S$ is *reachable* from $F$ under $R$ if there are a natural number $n$ and states $S_0,\ldots,S_n$ such that

- $S_0 = \emptyset \parallel F$, with empty trail;
- $S_i \Longrightarrow_R S_{i+1}$ is an [Abstract DPLL step](../abstract-dpll-with-learning.md) for each $0 \le i < n$;
- $S_n = S$.

The case $n=0$ is allowed.
