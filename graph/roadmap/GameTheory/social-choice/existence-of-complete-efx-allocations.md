# Existence of complete EFX allocations

Let $N$ be a finite nonempty set of $n \ge 1$ agents and $M$ a finite set of indivisible goods, and let each agent $i$ have an
additive valuation $v_i$ with $v_i(g) \ge 0$ for every good $g$. An allocation $(X_1, \dots, X_n)$ consists of pairwise disjoint, possibly empty bundles whose union is $M$ (every good is allocated). It is *envy-free up to any good* (EFX) if for all agents $i, j$ and every good
$g \in X_j$,

$$v_i(X_i) \ge v_i(X_j \setminus \{g\}).$$

This is the strong convention: the condition is required for every good in $X_j$, including goods that agent
$i$ values at zero. A weaker convention, used in some of the literature, quantifies only over goods $g$ with
$v_i(g) > 0$, and existence results under one convention do not automatically transfer to the other.

**Question posed by the cited sources.** Does every instance with additive valuations admit a complete EFX allocation?

**Status (as of the sources below).** Complete EFX allocations are known to exist for two agents and, by
Chaudhury, Garg and Mehlhorn, for three agents with additive valuations. For four or more agents these sources leave the general question unresolved. Alkassar, Fouz and Mehlhorn (2026) prove existence, in the strong sense above, for four
additive agents with at most nine goods; this is progress on the four-agent case, not a solution.

## Expansion

1. Use the linked definitions for a finite nonempty agent set, finite indivisible goods, nonnegative additive valuations, and pairwise disjoint bundles that may be empty. Completeness requires their union to be the entire set of goods. Keep the all-goods EFX predicate distinct from the positive-goods-only convention, which tests removal only when the comparing agent values the removed good positively.
2. Use the existing two-agent monotone-valuation and three-agent additive-valuation existence pages for the respective cases. The three-agent perturbation explains why ties and zero-valued goods do not have to be excluded. Keep the four-agent case with at most nine goods separate: it requires proof of a complete allocation for every such nonnegative additive instance under the all-goods convention, including zero-valued removals.
3. Retain unrestricted existence as the research question posed by the cited sources, not as a certification of current status. A counterexample must give an exact finite valuation instance and show that every complete allocation violates an all-goods EFX inequality. Failure of a particular algorithm does not establish nonexistence.

## Depends on

- [Nonnegative additive valuation of indivisible goods](nonnegative-additive-valuation.md)
- [Partial EFX allocation with an unallocated pool](fair-division-frontiers/efx-allocations-charity-and-counterexamples/partial-efx-allocation-with-pool.md): the EFX condition, tested for every good of the other bundle.
- [Is Complete](fair-division-frontiers/efx-allocations-charity-and-counterexamples/is-complete.md)

## Proof depends on

- [EFX exists for two agents with arbitrary monotone valuations](fair-division-frontiers/efx-allocations-charity-and-counterexamples/efx-two-agents-monotone-valuations.md)
- [Complete EFX allocations exist for three additive agents](../not-yet-classified/part-02/exists-is-complete-partial-efxpredicate.md)
- [Reduction of three-agent strong EFX to distinct bundle values](efx-nondegenerate-reduction.md)

## Sources


- B. R. Chaudhury, J. Garg and K. Mehlhorn, *EFX exists for three agents*, EC 2020; arXiv:2002.05119, abstract. <https://arxiv.org/abs/2002.05119>
- E. Alkassar, M. Fouz and K. Mehlhorn, *Complete EFX allocations exist for four additive agents and up to nine goods*, arXiv:2608.08590, abstract. <https://arxiv.org/abs/2608.08590>
- Bhaskar Ray Chaudhury, Jugal Garg, and Kurt Mehlhorn, EFX Exists for Three Agents, ACM EC (2020), arXiv:2002.05119v3, Section 2, Lemma 1, pp. 5–6, and Section 4, Theorem 20, p. 21.

