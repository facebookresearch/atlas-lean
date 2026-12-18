# Improvements for an agent in a housing market

Consider a Shapley–Scarf housing market
with a finite nonempty set $A$ of agents, a set $H$ of houses, the endowment $e : A \to H$, a
bijection that gives each agent the house it owns, and for each agent $j$ a strict total order
$\succ_j$ on $H$, its preference. A house $k$ is acceptable to $j$ under $\succ_j$ if $k = e(j)$
or $k \succ_j e(j)$. For another profile $\tilde\succ = (\tilde\succ_j)_{j \in A}$ of strict
total orders on $H$ and an agent $i \in A$, $\tilde\succ$ is an improvement for $i$ with respect
to $\succ$ if:

1. $\tilde\succ_i = \succ_i$;
2. for every agent $j \ne i$ and every house $k$ acceptable to $j$ under $\succ_j$,
   $e(i) \succ_j k$ implies $e(i) \mathrel{\tilde\succ_j} k$;
3. for every agent $j \ne i$ and all houses $k, l \ne e(i)$, $k \succ_j l$ if and only if
   $k \mathrel{\tilde\succ_j} l$.

## Sources

- introduced here, for the definition of an improvement in Section 3 (p. 13) of P. Biró, F. Klijn, X. Klimentova and A. Viana, *Shapley–Scarf housing markets: respecting improvement, integer programming, and kidney exchange*, arXiv:2102.00167v1 (January 2021, the version read; published in Mathematics of Operations Research 49 (2024), 1938–1972, not read), which is stated there for at least two agents with weak preferences, with its third clause for the pairs of houses acceptable to $j$; here preferences are strict total orders on all houses, so the indifference part of its second clause is vacuous, and the third clause is required for all pairs of houses other than $e(i)$.
