# Strong connectivity and the conditional Rasch estimate

Let $N\ge 1$ people answer the same $k\ge 1$ items, with independent binary Rasch responses at fixed abilities and item difficulties. Given the observed raw scores, consider the conditional log-likelihood on $\sum_{i=1}^k\beta_i=0$. Discard people with score $0$ or $k$. On the $k$ items draw an arc $i\to j$ if at least one remaining person answered $i$ correctly and $j$ incorrectly.

The claim attributed to Fischer (1981) is that a finite maximizing vector exists and is unique if and only if every item can reach every other item by a directed path. Allow a path of length zero from an item to itself.

## Expansion

- The conditional log-likelihood is strictly concave on the zero-sum space if at least one person has a score strictly between $0$ and $k$.
- If the item graph is strongly connected, the conditional log-likelihood attains its maximum on that space.
- If the item graph is not strongly connected, the conditional log-likelihood has no unique maximizer on that space.

## Depends on

- [Conditional log-likelihood for Rasch item difficulties](conditional-log-likelihood-for-rasch-item-difficulties.md)
- [Strongly connected vertex set of a digraph](../../../../../../GraphTheory/directed-graphs/tournaments/highly-connected-tournaments/is-strongly-connected-on.md)

## Proof depends on

- [Directional derivative of log-sum-exp](../../../../../../Analysis/special-functions/elementary-transcendental-functions/log-sum-exp-softmax-and-softplus/has-deriv-at-log-sum-exp-line.md)
- [Derivative of a softmax mean along a line of scores](../../../../../../Analysis/special-functions/elementary-transcendental-functions/log-sum-exp-softmax-and-softplus/has-deriv-at-dot-product-softmax.md)
- [Minimisation of a coercive convex functional](../../../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/minimum-of-a-coercive-convex-functional.md)

## Sources

- G. H. Fischer, *On the existence and uniqueness of maximum-likelihood estimates in the Rasch model*, Psychometrika 46(1) (1981), pp. 59–77 (not read; unverified), <https://eric.ed.gov/?id=EJ246453>. The graph criterion is the target to verify.
- G. Rasch, *Probabilistic Models for Some Intelligence and Attainment Tests*, Danish Institute for Educational Research, 1960 (not read; unverified), <https://psycnet.apa.org/record/1962-07791-000>. Background on the model.
