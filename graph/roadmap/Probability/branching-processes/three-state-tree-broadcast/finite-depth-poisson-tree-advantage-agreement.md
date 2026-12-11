# Finite-depth Poisson-tree advantage under matched observation laws

Fix $d\ge 0$, a correlation $-1/2\le\lambda\le1$, and a depth $h$. In the two pinned Poisson-tree specifications, identify their depth-zero observation types by the identity on the three spins. At successor depth, match observations by taking the multiset image of the matching at the previous depth. This gives a bijection $e_h$ between the two observation types; its inverse maps the multiset by the inverse at the previous depth.

Suppose the root-conditional masses agree under this matching. Then the two marginal-weighted advantages are equal at depth $h$. In particular, the first specification's uniform coordinates at null observations and the second specification's zero coordinates there do not change the equality.

## Depends on

- [Three-state broadcast law and multiset observations](three-state-multiset-observation.md)
- [Poisson Offspring](poisson-offspring.md)
- [Expected TV](expected-tv.md)

## Proof depends on

- [Observation Law succ](observation-law-succ.md)
- [Posterior apply of marginal ne zero](posterior-apply-of-marginal-ne-zero.md)
- [Posterior mul marginal](posterior-mul-marginal.md)
- [Summable tv Contribution](summable-tv-contribution.md)

## Expansion

To establish the matching hypothesis, compare the channel entries and the Poisson atoms $e^{-d}d^k/k!$. At depth zero both conditional laws are point masses at the given root spin. For the successor step, mix the matched child laws over the same transmitted spin. At each fixed offspring count, the law of the independent child list is transported by applying the matching to each entry. The map from lists to multisets commutes with that entrywise map, so forgetting order and mixing over the common count law preserve the matching.

For the comparison of the advantages, let $P_i(x)$ denote the conditional mass at $x$ given root spin $i$ in the first specification. The matching hypothesis identifies it with the other conditional mass at $e_h(x)$. Both marginal masses are then $m(x)=\tfrac13\sum_i P_i(x)$. For $m(x)>0$, the two posterior formulas give the same coordinates, $P_i(x)/(3m(x))$ and $(P_i(x)/3)/m(x)$. For $m(x)=0$ neither posterior convention contributes to the weighted sum: the marginal weight is zero. Reindex the sum by $e_h$ to compare the advantages. The weighted half-$\ell^1$ terms are nonnegative and bounded by the marginal masses, so this reindexing needs no further convergence assumption.

## Sources

- [ThreeStateSupercritical.lean, pinned definitions of observations, Poisson law, marginal, posterior and advantage](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThreeStateSupercritical.lean#L18-L85).
- [ThreeStateTreeClauses.lean, pinned observation recursion and joint, marginal, posterior and advantage formulas](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThreeStateTreeClauses.lean#L32-L83).
- [ATLAS, `ThreeStateBroadcast` at the pinned revision](https://github.com/facebookresearch/atlas-lean/blob/f9e34da2475ade7d9ce7af74a1d17aef8d9713a4/MathlibExt/Probability/BranchingProcess/ThreeStateBroadcast.lean#L249-L355): the marginal is the sum of joint masses, Bayes' formula holds for nonzero marginal, and weighted total variation vanishes at zero marginal and is summable.
