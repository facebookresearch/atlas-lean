# Strong connectivity and the conditional Rasch estimate

Let $N\ge 1$ people answer the same $k\ge 1$ items, with independent binary Rasch responses at fixed abilities and item difficulties. Given the observed raw scores, consider the conditional log-likelihood on $\sum_{i=1}^k\beta_i=0$. Discard people with score $0$ or $k$. On the $k$ items draw an arc $i\to j$ if at least one remaining person answered $i$ correctly and $j$ incorrectly.

The claim attributed to Fischer (1981) is that a finite maximizing vector exists and is unique if and only if every item can reach every other item by a directed path. Allow a path of length zero from an item to itself.

## Expansion

The strict concavity, the existence of a maximizer on a strongly connected item graph, and the failure of existence or uniqueness on every other item graph have pages of their own, listed below. It remains to compare the criterion with the statement in the article by Fischer cited below, including its treatment of people with score $0$ or $k$.

## Depends on

- [Conditional log-likelihood for Rasch item difficulties](conditional-log-likelihood-for-rasch-item-difficulties.md)
- [Strongly connected vertex set of a digraph](../../../../../../GraphTheory/directed-graphs/tournaments/highly-connected-tournaments/is-strongly-connected-on.md)

## Proof depends on

- [Strict concavity of the conditional Rasch log-likelihood](strict-concavity-of-the-conditional-rasch-log-likelihood.md)
- A strictly concave function has at most one maximizer on a convex set (`StrictConcaveOn.eq_of_isMaxOn` in Mathlib).
- [The conditional Rasch log-likelihood attains its maximum on a strongly connected item graph](conditional-rasch-likelihood-on-a-strongly-connected-item-graph.md)
- [The conditional Rasch log-likelihood has no unique maximizer on an item graph that is not strongly connected](conditional-rasch-likelihood-on-an-item-graph-that-is-not-strongly-connected.md)

## Sources

- G. H. Fischer, *On the existence and uniqueness of maximum-likelihood estimates in the Rasch model*, Psychometrika 46(1) (1981), pp. 59–77 (not read; unverified), <https://eric.ed.gov/?id=EJ246453>. The graph criterion is the target to verify.
- G. Rasch, *Probabilistic Models for Some Intelligence and Attainment Tests*, Danish Institute for Educational Research, 1960 (not read; unverified), <https://psycnet.apa.org/record/1962-07791-000>. Background on the model.
