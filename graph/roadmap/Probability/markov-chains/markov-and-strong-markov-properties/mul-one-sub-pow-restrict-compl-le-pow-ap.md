# A first-passage bound

Let $\kappa$ be a Markov kernel on $S$ and let $A \subseteq S$ be
measurable. If the chain started anywhere in $A$ is in $A$ at each time $j \le m$ with
probability at least $c$, then for any starting state $x \in S$ (no $x \notin A$ assumption is needed), the chain started at $x$ is in $A$ at time $m$ with
probability at least $c (1 - P_x(\tau_A > m))$, where $P_x(\tau_A > m) = \kappa_{A^c}^m(x, S)$,
with $\kappa_{A^c}$ the kernel `κ.restrict hA.compl`, is the probability of staying outside $A$
at times $1, \dots, m$.

## Sources

- derived here, by the first-passage decomposition at the entrance time into $A$, written as an induction on $m$.
