# Infinite Abstract DPLL derivation

Fix a [rule set](../../../dpll-algorithm/abstract-dpll-states-and-decision-levels/rule-set.md) $R$ and a finite set $F$ of input clauses. A sequence of [states](../../../dpll-algorithm/abstract-dpll-states-and-decision-levels/state.md) $(S_i)_{i\ge 0}$ is an *infinite derivation* for $F$ under $R$ if it starts at $S_0 = \emptyset \parallel F$, with empty trail, and $S_i \Longrightarrow_R S_{i+1}$ is an [Abstract DPLL step](../abstract-dpll-with-learning.md) for every natural number $i$.
