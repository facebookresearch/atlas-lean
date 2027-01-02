# Independence of processes is preserved by modifications

Let $P$ be a measure on a measurable space $\Omega$. For each $i$ in an index set $I$, let $T_i$ be a set of
times and let $X^i_t,Y^i_t\colon\Omega\to E_{i,t}$ for $t\in T_i$, where each $E_{i,t}$ is a measurable space.
Suppose that the maps $\omega\mapsto (X^i_t(\omega))_{t\in T_i}$, with the product σ-algebras on their targets,
are [independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
under $P$. If $X^i_t=Y^i_t$ almost everywhere for each $i,t$, then the maps
$\omega\mapsto (Y^i_t(\omega))_{t\in T_i}$ are also independent under $P$.

The exceptional set may depend on $i,t$. No measurability of the maps is assumed. Independence includes the
empty subfamily, for which the product rule reads $P(\Omega)=1$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `ProbabilityTheory.iIndepFun.process_congr` (`Mathlib/Probability/Independence/Process/Basic.lean`, lines 412–416).
