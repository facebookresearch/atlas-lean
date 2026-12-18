# Reduction of three-agent strong EFX to distinct bundle values

Let $M=\{g_1,\ldots,g_m\}$ be a finite set of $m\ge 0$ distinct indivisible goods, with nonnegative additive valuations $v_1,v_2,v_3$. Choose $\varepsilon>0$ such that $2^{m+1}\varepsilon<v_i(S)-v_i(T)$ for every $i\in\{1,2,3\}$ and $S,T\subseteq M$ with $v_i(S)>v_i(T)$; if there are no such comparisons, any $\varepsilon>0$ is allowed. For $i\in\{1,2,3\}$ and $S\subseteq M$, set $v_i^\varepsilon(S)=v_i(S)+\varepsilon\sum_{1\le j\le m,\ g_j\in S}2^j$. Call an allocation $(X_1,X_2,X_3)$ strong EFX for valuations $(u_1,u_2,u_3)$ if $u_i(X_i)\ge u_i(X_j\setminus\{g\})$ for all $i,j\in\{1,2,3\}$ and every $g\in X_j$, including goods that agent $i$ values at zero. For each agent, distinct subsets of $M$ have distinct perturbed values. Every complete allocation that is strong EFX for $(v_1^\varepsilon,v_2^\varepsilon,v_3^\varepsilon)$ is also strong EFX for $(v_1,v_2,v_3)$, with the same bundles.

## Depends on

- [Nonnegative additive valuation of indivisible goods](nonnegative-additive-valuation.md)
- [Partial EFX allocation with an unallocated pool](fair-division-frontiers/efx-allocations-charity-and-counterexamples/partial-efx-allocation-with-pool.md): the EFX condition, tested for every good of the other bundle.
- [Is Complete](fair-division-frontiers/efx-allocations-charity-and-counterexamples/is-complete.md)

## Proof depends on

- [Binary perturbation preserves strict bundle comparisons](efx-perturbation-preserves-comparisons.md)

## Sources

- Bhaskar Ray Chaudhury, Jugal Garg, and Kurt Mehlhorn, EFX Exists for Three Agents, ACM EC (2020), arXiv:2002.05119v3, Section 2, Lemma 1(2), pp. 5–6.
